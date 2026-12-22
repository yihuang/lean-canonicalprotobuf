/-
  Canonical Protobuf: the `proto_msg` command.

  `proto_msg` attaches the protobuf metadata that a hand-written Lean
  structure cannot express — **field numbers** and, where a host type is
  ambiguous, the proto scalar type — to an existing structure.  Everything else
  (names, host types, docstrings) is read off the structure itself, so the
  structure stays an ordinary Lean declaration and the metadata stays in Lean
  source.

  ```lean
  structure Friend where
    name : String := ""
    id   : Int32  := 0

  proto_msg Friend where
    name = 1
    id   = 2

  structure Person where
    name   : String        := ""
    id     : Int32         := 0
    scores : List UInt32   := []
    email  : Option String := none
    friend : Option Friend := none

  proto_msg Person where
    name   = 1
    id     = 2 as sint32
    scores = 3
    email  = 4
    friend = 5
  ```

  The field's *shape* is inferred from its type:

  | Lean field type              | `FieldTy`                              |
  |------------------------------|----------------------------------------|
  | `T` (a host scalar type)     | `.scalar st`                           |
  | `Option T`                   | `.optional st`                         |
  | `Option β` (β has `Proto`)   | `.message β.schema.fields`             |
  | `β` (β has `Proto` and `Inhabited`) | `.message β.schema.fields`, always present |
  | `List T`                     | `.repeated (.scalar st)`               |
  | `List β` (β has `Proto`)     | `.repeated (.message β.schema.fields)` |

  `as st` chooses between proto scalar types that share a host type
  (`int32`/`sint32`/`sfixed32` all have host type `Int32`; the default is the
  first of `int32`, `int64`, `uint32`, `uint64`).

  A bare `β` field has no way to represent absence: encoding always writes the
  field (even when it is the empty message), and decoding a message that omits
  it yields `β`'s `Inhabited.default`.  Use `Option β` when the empty message
  and the absent field must stay distinguishable.

  For each `proto_msg` the command adds two declarations:

  * `Person.schema : CanonicalSchema` — the wire contract, sorted by number
    (the structure's declaration order need not match the numbers);
  * `Person.instProto : Proto Person` — the instance carrying `schema`,
    `toStruct` and `ofMsg`; `Proto.toBytes`/`Proto.ofBytes` then encode and
    decode values of the structure directly.

  Checks performed at elaboration time: every structure field must be listed
  exactly once, every listed name must be a structure field, numbers must be
  literals in `1 .. 2^29 - 1` and pairwise distinct, every field type must fit
  the table above (so proof-carrying and dependent fields are rejected), and
  the structure must not `extends` another structure or take type parameters.
-/
import Lean
import CanonicalProtobuf.Proto

namespace CanonicalProto

open Lean Elab Command Term Meta

declare_syntax_cat protoMsgField
syntax ident " = " num (" as " ident)? : protoMsgField
syntax (name := protoMsgCmd) "proto_msg " ident " where " protoMsgField* : command

/-! ### Scalar types -/

/-- Scalar types in default choice order: the first one whose host type matches
is the default for an ambiguous host type. -/
private def scalarTyOrder : List (String × ScalarTy) :=
  [("int32", .int32), ("int64", .int64), ("uint32", .uint32), ("uint64", .uint64),
   ("uvarint", .uvarint), ("bool", .bool), ("string", .string), ("bytes", .bytes),
   ("sint32", .sint32), ("sint64", .sint64), ("fixed32", .fixed32),
   ("fixed64", .fixed64), ("sfixed32", .sfixed32), ("sfixed64", .sfixed64),
   ("enum", .enum)]

private def scalarTyName : ScalarTy → String
  | .int32 => "int32"
  | .int64 => "int64"
  | .uint32 => "uint32"
  | .uint64 => "uint64"
  | .sint32 => "sint32"
  | .sint64 => "sint64"
  | .fixed32 => "fixed32"
  | .fixed64 => "fixed64"
  | .sfixed32 => "sfixed32"
  | .sfixed64 => "sfixed64"
  | .bool => "bool"
  | .enum => "enum"
  | .string => "string"
  | .bytes => "bytes"
  | .uvarint => "uvarint"

private def parseScalarTy (s : String) : Option ScalarTy :=
  (scalarTyOrder.find? (fun p => p.1 == s)).map Prod.snd

private def scalarTyExpr : ScalarTy → Expr
  | .int32 => Lean.mkConst ``ScalarTy.int32
  | .int64 => Lean.mkConst ``ScalarTy.int64
  | .uint32 => Lean.mkConst ``ScalarTy.uint32
  | .uint64 => Lean.mkConst ``ScalarTy.uint64
  | .sint32 => Lean.mkConst ``ScalarTy.sint32
  | .sint64 => Lean.mkConst ``ScalarTy.sint64
  | .fixed32 => Lean.mkConst ``ScalarTy.fixed32
  | .fixed64 => Lean.mkConst ``ScalarTy.fixed64
  | .sfixed32 => Lean.mkConst ``ScalarTy.sfixed32
  | .sfixed64 => Lean.mkConst ``ScalarTy.sfixed64
  | .bool => Lean.mkConst ``ScalarTy.bool
  | .enum => Lean.mkConst ``ScalarTy.enum
  | .string => Lean.mkConst ``ScalarTy.string
  | .bytes => Lean.mkConst ``ScalarTy.bytes
  | .uvarint => Lean.mkConst ``ScalarTy.uvarint

/-! ### Field classification -/

/-- The shape of a field, inferred from its Lean type and the `as` override. -/
private inductive FieldShape where
  | scalar (st : ScalarTy)
  | optional (st : ScalarTy)
  | message (α inst : Expr)
  | messagePresent (α inst dflt : Expr)
  | repScalar (st : ScalarTy)
  | repMessage (α inst : Expr)

/-- Is `ty` definitionally `Host st`?  Returns the first `st` in default
order for which this holds. -/
private def hostScalar? (ty : Expr) : MetaM (Option ScalarTy) :=
  withTransparency .all do
    for (_, st) in scalarTyOrder do
      if ← isDefEq ty (mkApp (Lean.mkConst ``Host) (scalarTyExpr st)) then
        return some st
    return none

private def isHostTy (ty : Expr) (st : ScalarTy) : MetaM Bool :=
  withTransparency .all <| isDefEq ty (mkApp (Lean.mkConst ``Host) (scalarTyExpr st))

/-- Synthesize the `Proto` instance for a nested message type. -/
private def protoInstance (fname : Name) (α : Expr) : TermElabM Expr := do
  try synthInstance (mkApp (Lean.mkConst ``Proto) α)
  catch _ => do
    let msg ← ppExpr α
    throwError "proto_msg: field '{fname}': unsupported field type {msg} (expected a host \
      scalar type, `Option`/`List` of one, or `Option`/`List` of a type with a `Proto` instance)"

/-- Classify a field: its shape and the type expression used for its slot. -/
private def classifyField (fname : Name) (ty : Expr) (override : Option ScalarTy) :
    TermElabM FieldShape := do
  let pick (inner : Expr) (mk : ScalarTy → FieldShape) (default : ScalarTy) :
      TermElabM FieldShape := do
    match override with
    | some o =>
        unless ← isHostTy inner o do
          throwError "proto_msg: field '{fname}': `as {scalarTyName o}` does not match its \
            host type (the host type corresponds to `{scalarTyName default}`)"
        pure (mk o)
    | none => pure (mk default)
  if ty.isAppOfArity ``Option 1 then
    let inner := ty.appArg!
    match ← hostScalar? inner with
    | some st => pick inner (fun st => .optional st) st
    | none =>
        if override.isSome then
          throwError "proto_msg: field '{fname}': `as` only applies to scalar fields"
        let inst ← protoInstance fname inner
        pure (.message inner inst)
  else if ty.isAppOfArity ``List 1 then
    let inner := ty.appArg!
    match ← hostScalar? inner with
    | some st => pick inner (fun st => .repScalar st) st
    | none =>
        if override.isSome then
          throwError "proto_msg: field '{fname}': `as` only applies to scalar fields"
        let inst ← protoInstance fname inner
        pure (.repMessage inner inst)
  else
    match ← hostScalar? ty with
    | some st => pick ty (fun st => .scalar st) st
    | none =>
        if override.isSome then
          throwError "proto_msg: field '{fname}': `as` only applies to scalar fields"
        let inst ← protoInstance fname ty
        -- a bare message field is always present on encode; on decode an
        -- absent field becomes its default value, so the type must have one
        let inh ←
          try synthInstance (Lean.mkApp (Lean.mkConst ``Inhabited [1]) ty)
          catch _ => do
            let msg ← ppExpr ty
            throwError "proto_msg: field '{fname}': a bare message field of type {msg} needs a \
              default value for absent fields; add `deriving Inhabited`, or write \
              `Option` around the type"
        let dflt := Lean.mkApp2 (Lean.mkConst ``Inhabited.default [1]) ty inh
        pure (.messagePresent ty inst dflt)

/-! ### Expression builders -/

private def pairTy : Expr :=
  mkApp2 (Lean.mkConst ``Prod [0, 0]) (Lean.mkConst ``Nat) (Lean.mkConst ``FieldTy)

private def mkSchemaList (fs : List (Nat × Expr)) : Expr :=
  match fs with
  | [] => mkApp (Lean.mkConst ``List.nil [0]) pairTy
  | (n, ty) :: rest =>
      mkApp3 (Lean.mkConst ``List.cons [0]) pairTy
        (mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``Nat) (Lean.mkConst ``FieldTy)
          (mkNatLit n) ty)
        (mkSchemaList rest)

private def schemaFieldsOf (α inst : Expr) : Expr :=
  mkApp (Lean.mkConst ``CanonicalSchema.fields)
    (mkApp2 (Lean.mkConst ``Proto.schema) α inst)

private def fieldTyExprOf : FieldShape → Expr
  | .scalar st => mkApp (Lean.mkConst ``FieldTy.scalar) (scalarTyExpr st)
  | .optional st => mkApp (Lean.mkConst ``FieldTy.optional) (scalarTyExpr st)
  | .message α inst => mkApp (Lean.mkConst ``FieldTy.message) (schemaFieldsOf α inst)
  | .messagePresent α inst _ => mkApp (Lean.mkConst ``FieldTy.message) (schemaFieldsOf α inst)
  | .repScalar st =>
      mkApp (Lean.mkConst ``FieldTy.repeated) (mkApp (Lean.mkConst ``ElemTy.scalar) (scalarTyExpr st))
  | .repMessage α inst =>
      mkApp (Lean.mkConst ``FieldTy.repeated) (mkApp (Lean.mkConst ``ElemTy.message) (schemaFieldsOf α inst))

private def slotExprOf (shape : FieldShape) (proj : Expr) : Expr :=
  match shape with
  | .scalar st => mkApp2 (Lean.mkConst ``Slot.ofHost) (scalarTyExpr st) proj
  | .optional st => mkApp2 (Lean.mkConst ``Slot.ofOption) (scalarTyExpr st) proj
  | .message α inst => mkAppN (Lean.mkConst ``messageSlot) #[α, inst, proj]
  | .messagePresent α inst _ => mkAppN (Lean.mkConst ``messageSlotPresent) #[α, inst, proj]
  | .repScalar st => mkApp2 (Lean.mkConst ``Slot.ofScalarList) (scalarTyExpr st) proj
  | .repMessage α inst => mkAppN (Lean.mkConst ``messagesSlot) #[α, inst, proj]

private def decoderExprOf (shape : FieldShape) (num : Nat) (mVar : Expr) : Expr :=
  match shape with
  | .scalar st =>
      mkAppN (Lean.mkConst ``decodeScalarField) #[scalarTyExpr st, mkNatLit num, mVar]
  | .optional st =>
      mkAppN (Lean.mkConst ``decodeOptionalField) #[scalarTyExpr st, mkNatLit num, mVar]
  | .message α inst =>
      mkAppN (Lean.mkConst ``decodeMessageField) #[α, inst, mkNatLit num, mVar]
  | .messagePresent α inst dflt =>
      mkAppN (Lean.mkConst ``decodeMessageFieldDefault)
        #[α, inst, dflt, mkNatLit num, mVar]
  | .repScalar st =>
      mkAppN (Lean.mkConst ``decodeRepeatedField) #[scalarTyExpr st, mkNatLit num, mVar]
  | .repMessage α inst =>
      mkAppN (Lean.mkConst ``decodeMessageListField) #[α, inst, mkNatLit num, mVar]

/-! ### The command -/

private abbrev FieldItem := Ident × TSyntax `num × Option Ident

private def parseFieldItem (it : TSyntax `protoMsgField) : CommandElabM FieldItem := do
  match it with
  | `(protoMsgField| $fid:ident = $n:num as $tid:ident) => pure (fid, n, some tid)
  | `(protoMsgField| $fid:ident = $n:num) => pure (fid, n, none)
  | _ => throwError "proto_msg: malformed entry; expected `field = number [as type]`"

private structure FieldPlan where
  name : Name
  num : Nat
  shape : FieldShape
  projFn : Name
  valueTy : Expr

private def mkDef (name : Name) (type value : Expr) : Declaration :=
  Declaration.defnDecl {
    name := name
    levelParams := []
    type := type
    value := value
    hints := .regular 1
    safety := .safe }

/-- Add `structName.schema` and the `Proto` instance for an existing structure,
from field numbers and optional proto scalar-type overrides.  This is the work
behind `proto_msg`; `schema%` also calls it after generating the structures. -/
def addProtoMsg (structName : Name) (nums : Array (Name × Nat × Option ScalarTy)) :
    CommandElabM Unit := do
  let schemaName : Name := Name.str structName "schema"
  let instName : Name := Name.str structName "instProto"
  let terms ← liftTermElabM do
    let env ← getEnv
    let some sinfo := getStructureInfo? env structName
      | throwError "proto_msg: '{structName}' is not a structure"
    -- classify every field
    let mut plans : Array FieldPlan := #[]
    for (fname, num, override) in nums do
      let some fi := sinfo.fieldInfo.find? (fun fi => fi.fieldName == fname)
        | throwError "proto_msg: '{structName}' has no field '{fname}'"
      let projTy ← inferType (Lean.mkConst fi.projFn)
      let valTy ← forallTelescope projTy fun xs body => do
        if body.hasAnyFVar (fun fv => xs.any (fun x => x.fvarId! == fv)) then
          throwError "proto_msg: field '{fname}': dependent field types are not supported"
        pure body
      let shape ← classifyField fname valTy override
      plans := plans.push ⟨fname, num, shape, fi.projFn, valTy⟩
    let sorted := plans.toList.mergeSort (fun a b => a.num < b.num)
    -- `toStruct` spine and the schema field list, built together so both use
    -- exactly the same `FieldTy` expressions
    let rec buildStruct (x : Expr) : List FieldPlan → TermElabM (Expr × Expr)
      | [] => pure (Lean.mkConst ``Struct.nil, mkSchemaList [])
      | p :: rest => do
          let (restSpine, restSchema) ← buildStruct x rest
          let tyE := fieldTyExprOf p.shape
          let proj := mkApp (Lean.mkConst p.projFn) x
          let slot := slotExprOf p.shape proj
          let spine := mkAppN (Lean.mkConst ``Struct.cons)
            #[mkNatLit p.num, tyE, restSchema, slot, restSpine]
          let schema := mkApp3 (Lean.mkConst ``List.cons [0]) pairTy
            (mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``Nat) (Lean.mkConst ``FieldTy)
              (mkNatLit p.num) tyE)
            restSchema
          pure (spine, schema)
    let (toStructTerm, fieldsExpr) ← withLocalDeclD `x (Lean.mkConst structName) fun x => do
      let (spine, fieldsExpr) ← buildStruct x sorted
      let lam ← mkLambdaFVars #[x] spine
      pure (lam, fieldsExpr)
    -- `Schema.wf fields = true`; the kernel decides it because everything is a
    -- literal list (nested schema references reduce through `Proto.schema`)
    let wfTy := mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool)
      (mkApp (Lean.mkConst ``Schema.wf) fieldsExpr) (Lean.mkConst ``Bool.true)
    let proof ← mkDecideProof wfTy
    let schemaTerm ← instantiateMVars (mkApp2 (Lean.mkConst ``CanonicalSchema.mk) fieldsExpr proof)
    -- `ofMsg`: bind each field's decoder in declaration order, then build the value
    let declOrder := sinfo.fieldNames.toList
    let pending := declOrder.map fun fn =>
      match plans.toList.find? (fun p => p.name == fn) with
      | some p => (p, p.valueTy)
      | none => (⟨fn, 0, .scalar .int32, fn, Lean.mkConst ``Nat⟩, Lean.mkConst ``Nat)
    let ofMsgTerm ← withLocalDeclD `m (Lean.mkConst ``Msg) fun mVar => do
      let rec chain (pending : List (FieldPlan × Expr)) (acc : List (Name × Expr)) :
          TermElabM Expr := do
        match pending with
        | [] =>
            let ctor := Lean.mkConst (Name.str structName "mk")
            let args := declOrder.map fun fn =>
              match acc.find? (fun p => p.1 == fn) with
              | some p => p.2
              | none => Lean.mkConst ``Bool.true
            pure (mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst structName)
              (mkAppN ctor args.toArray))
        | (p, vty) :: rest =>
            let dec := decoderExprOf p.shape p.num mVar
            withLocalDeclD p.name vty fun v => do
              let body ← chain rest ((p.name, v) :: acc)
              let lam ← mkLambdaFVars #[v] body
              pure (mkAppN (Lean.mkConst ``seqOpt) #[vty, Lean.mkConst structName, dec, lam])
      let body ← chain pending []
      mkLambdaFVars #[mVar] body
    let instTerm := mkAppN (Lean.mkConst ``Proto.mk)
      #[Lean.mkConst structName, Lean.mkConst schemaName, toStructTerm, ofMsgTerm]
    pure (← instantiateMVars schemaTerm, ← instantiateMVars instTerm)
  let (schemaTerm, instTerm) := terms
  liftCoreM <| addAndCompile (mkDef schemaName (Lean.mkConst ``CanonicalSchema) schemaTerm)
  liftCoreM <| addAndCompile (mkDef instName (mkApp (Lean.mkConst ``Proto) (Lean.mkConst structName)) instTerm)
  setReducibilityStatus instName .instanceReducible
  liftTermElabM <| addInstance instName .global 1000

@[command_elab protoMsgCmd]
private def elabProtoMsg : CommandElab := fun stx => do
  match stx with
  | `(proto_msg $id:ident where $items:protoMsgField*) => do
      let structName ← liftCoreM <| realizeGlobalConstNoOverload id
      let env ← getEnv
      let some info := getStructureInfo? env structName
        | throwError "proto_msg: '{structName}' is not a structure in scope"
      if !info.parentInfo.isEmpty then
        throwError "proto_msg: structure '{structName}' extends another structure; not supported"
      match env.find? structName with
      | some (.inductInfo iv) =>
          if !iv.levelParams.isEmpty || iv.numParams != 0 then
            throwError "proto_msg: structure '{structName}' has type parameters; not supported"
      | _ => pure ()
      let mut nums : Array (Name × Nat × Option ScalarTy) := #[]
      for it in items do
        let (fid, nStx, tidOpt) ← parseFieldItem it
        let fname := fid.getId.eraseMacroScopes
        if nums.any (fun p => p.1 == fname) then
          throwError "proto_msg: field '{fname}' is listed twice"
        let some n := Syntax.isNatLit? nStx.raw
          | throwError "proto_msg: field '{fname}': the field number must be a numeral literal"
        if n < 1 || 2 ^ 29 ≤ n then
          throwError "proto_msg: field '{fname}': field number {n} out of range (1 ≤ n < 2^29)"
        if nums.any (fun p => p.2.1 == n) then
          throwError "proto_msg: field number {n} is used twice"
        let override ← match tidOpt with
          | none => pure none
          | some tid => do
              let s := tid.getId.eraseMacroScopes.toString
              match parseScalarTy s with
              | some st => pure (some st)
              | none => throwError "proto_msg: field '{fname}': unknown scalar type '{s}'"
        nums := nums.push (fname, n, override)
      for (fname, _, _) in nums do
        unless info.fieldNames.contains fname do
          throwError "proto_msg: '{structName}' has no field '{fname}'"
      for fn in info.fieldNames do
        unless nums.any (fun p => p.1 == fn) do
          throwError "proto_msg: field '{fn}' of '{structName}' has no number; every field must \
            be listed in `proto_msg`"
      addProtoMsg structName nums
  | _ => throwError "proto_msg: malformed command"

end CanonicalProto
