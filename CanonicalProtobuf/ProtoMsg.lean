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

  A `oneof` group is attached to a sum-type field with

  ```lean
  proto_msg Person where
    contact = oneof {
      email = 3
      phone = 4 as sint32
    }
  ```

  The Lean type must be a non-parameterized inductive with one payload per
  constructor.  `Option Contact` makes the oneof optional (`none` = unset); a
  bare `Contact` makes it required (encoding always writes one member and
  decoding a message with the group absent fails).  Member payloads are host
  scalar types or types with a `Proto` instance; `as` overrides ambiguous
  scalar types.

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

declare_syntax_cat protoMsgOneofMember
syntax ident " = " num (" as " ident)? : protoMsgOneofMember
declare_syntax_cat protoMsgField
syntax ident " = " num (" as " ident)? : protoMsgField
syntax ident " = " "oneof" "{" protoMsgOneofMember* "}" : protoMsgField
syntax (name := protoMsgCmd) "proto_msg " ident " where " protoMsgField* : command

/-- One member of a oneof as declared in `proto_msg` metadata: the Lean
constructor name, the field number, and an optional proto scalar override. -/
structure ProtoMemberSpec where
  ctor : Name
  num : Nat
  override : Option ScalarTy := none
  deriving Repr

/-- Metadata for one field of a `proto_msg` structure: either a normal field
or a whole oneof group attached to a sum-type field. -/
inductive ProtoFieldSpec where
  | plain (name : Name) (num : Nat) (override : Option ScalarTy)
  | oneof (name : Name) (group : Nat) (members : List ProtoMemberSpec)
  deriving Repr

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

private def parseScalarOverride (fname : Name) (tidOpt : Option Ident) : CommandElabM (Option ScalarTy) := do
  match tidOpt with
  | none => pure none
  | some tid => do
      let s := tid.getId.eraseMacroScopes.toString
      match parseScalarTy s with
      | some st => pure (some st)
      | none => throwError "proto_msg: field '{fname}': unknown scalar type '{s}'"

private def parseOneofMember (it : TSyntax `protoMsgOneofMember) : CommandElabM ProtoMemberSpec := do
  match it with
  | `(protoMsgOneofMember| $cid:ident = $n:num as $tid:ident) => do
      let ctor := cid.getId.eraseMacroScopes
      let some num := Syntax.isNatLit? n.raw
        | throwError "proto_msg: oneof member '{ctor}': the field number must be a numeral literal"
      let ov ← parseScalarOverride ctor (some tid)
      pure ⟨ctor, num, ov⟩
  | `(protoMsgOneofMember| $cid:ident = $n:num) => do
      let ctor := cid.getId.eraseMacroScopes
      let some num := Syntax.isNatLit? n.raw
        | throwError "proto_msg: oneof member '{ctor}': the field number must be a numeral literal"
      pure ⟨ctor, num, none⟩
  | _ => throwError "proto_msg: malformed oneof member; expected `constructor = number [as type]`"

private def parseFieldItem (it : TSyntax `protoMsgField) : CommandElabM ProtoFieldSpec := do
  match it with
  | `(protoMsgField| $fid:ident = oneof { $members:protoMsgOneofMember* }) => do
      let name := fid.getId.eraseMacroScopes
      let members ← members.mapM parseOneofMember
      pure (.oneof name 0 members.toList)
  | `(protoMsgField| $fid:ident = $n:num as $tid:ident) => do
      let fname := fid.getId.eraseMacroScopes
      let some num := Syntax.isNatLit? n.raw
        | throwError "proto_msg: field '{fname}': the field number must be a numeral literal"
      let ov ← parseScalarOverride fname (some tid)
      pure (.plain fname num ov)
  | `(protoMsgField| $fid:ident = $n:num) => do
      let fname := fid.getId.eraseMacroScopes
      let some num := Syntax.isNatLit? n.raw
        | throwError "proto_msg: field '{fname}': the field number must be a numeral literal"
      pure (.plain fname num none)
  | _ => throwError "proto_msg: malformed entry; expected `field = number [as type]` or `field = oneof with members`"

private inductive OneofKind where
  | scalar (st : ScalarTy)
  | message (α inst : Expr)

private structure OneofMemberPlan where
  ctorName : Name
  num : Nat
  kind : OneofKind
  payloadTy : Expr

private structure OneofPlan where
  fieldName : Name
  group : Nat
  optional : Bool
  sumTy : Expr
  indName : Name
  ctors : List (Name × Expr)
  projFn : Name
  members : List OneofMemberPlan

private inductive FieldPlan where
  | plain (name : Name) (num : Nat) (shape : FieldShape) (projFn : Name) (valueTy : Expr)
  | oneof (plan : OneofPlan) (valueTy : Expr)

private inductive EntryPlan where
  | plain (num : Nat) (shape : FieldShape) (projFn : Name)
  | oneof (num : Nat) (plan : OneofPlan) (member : OneofMemberPlan)

private def mkDef (name : Name) (type value : Expr) : Declaration :=
  Declaration.defnDecl {
    name := name
    levelParams := []
    type := type
    value := value
    hints := .regular 1
    safety := .safe }

private def ctorShortName (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def ctorNameMatches (spec : Name) (actual : Name) : Bool :=
  spec == actual || spec.toString == ctorShortName actual

private def classifyPayload (fname : Name) (payloadTy : Expr) (override : Option ScalarTy) :
    TermElabM OneofKind := do
  match ← hostScalar? payloadTy with
  | some defaultSt =>
      match override with
      | some o =>
          unless ← isHostTy payloadTy o do
            throwError "proto_msg: oneof constructor for field '{fname}': `as {scalarTyName o}` \
              does not match its host type (the host type corresponds to `{scalarTyName defaultSt}`)"
          pure (.scalar o)
      | none => pure (.scalar defaultSt)
  | none =>
      if override.isSome then
        throwError "proto_msg: oneof constructor for field '{fname}': `as` only applies to scalar members"
      let inst ← protoInstance fname payloadTy
      pure (.message payloadTy inst)

private def inductiveCtors (fieldName : Name) (sumTy : Expr) :
    TermElabM (Name × List (Name × Expr)) := do
  let env ← getEnv
  let some indName := sumTy.getAppFn.constName? | throwError
    "proto_msg: field '{fieldName}': a oneof field must have an inductive sum type, found {← ppExpr sumTy}"
  unless sumTy.isConstOf indName do
    throwError "proto_msg: field '{fieldName}': parameterized oneof sum types are not supported"
  let some (.inductInfo iv) := env.find? indName
    | throwError "proto_msg: field '{fieldName}': '{indName}' is not an inductive type"
  if !iv.levelParams.isEmpty || iv.numParams != 0 || iv.numIndices != 0 then
    throwError "proto_msg: field '{fieldName}': oneof sum type '{indName}' must be a non-parameterized \
      non-indexed inductive type"
  let mut result : List (Name × Expr) := []
  for cname in iv.ctors do
    let some (.ctorInfo cinfo) := env.find? cname
      | throwError "proto_msg: field '{fieldName}': missing constructor info for '{cname}'"
    let (ptyOpt, body) ← forallTelescope cinfo.type fun xs body => do
        if xs.size != 1 then
          throwError "proto_msg: field '{fieldName}': oneof constructor '{cname}' must take exactly \
            one payload argument"
        let pty ← inferType xs[0]!
        if pty.hasAnyFVar (fun fv => xs.any (fun x => x.fvarId! == fv)) then
          throwError "proto_msg: field '{fieldName}': dependent oneof constructor '{cname}' is not supported"
        pure (some pty, body)
    let some pty := ptyOpt | throwError "proto_msg: field '{fieldName}': bad constructor '{cname}'"
    unless body.isConstOf indName do
      throwError "proto_msg: field '{fieldName}': constructor '{cname}' does not return '{indName}'"
    result := (cname, pty) :: result
  pure (indName, result.reverse)

private def planOneof (specField : Name) (group : Nat)
    (members : List ProtoMemberSpec) (projFn : Name) (valTy : Expr) : TermElabM OneofPlan := do
  let (sumTy, optional) :=
    if valTy.isAppOfArity ``Option 1 then (valTy.appArg!, true) else (valTy, false)
  let (indName, ctors) ← inductiveCtors specField sumTy
  let mut planned : List OneofMemberPlan := []
  for m in members do
    let some (cname, pty) := ctors.find? (fun p => ctorNameMatches m.ctor p.1)
      | throwError "proto_msg: field '{specField}': sum type '{indName}' has no constructor '{m.ctor}'"
    if planned.any (fun p => p.ctorName == cname) then
      throwError "proto_msg: field '{specField}': constructor '{cname}' is listed twice"
    let kind ← classifyPayload specField pty m.override
    planned := planned ++ [⟨cname, m.num, kind, pty⟩]
  for (cname, _) in ctors do
    unless planned.any (fun p => p.ctorName == cname) do
      throwError "proto_msg: field '{specField}': constructor '{cname}' of '{indName}' is missing from \
        the oneof metadata"
  pure ⟨specField, group, optional, sumTy, indName, ctors, projFn, planned⟩

private def mkOptionCasesOn (α resultTy scrut noneBranch someBranch : Expr) : TermElabM Expr := do
  let optTy := mkApp (Lean.mkConst ``Option [0]) α
  let motive ← withLocalDeclD `s optTy fun s => mkLambdaFVars #[s] resultTy
  pure (mkAppN (Lean.mkConst ``Option.casesOn [Level.succ Level.zero, Level.zero])
    #[α, motive, scrut, noneBranch, someBranch])

private def mkSumExtract (plan : OneofPlan) (target : OneofMemberPlan) (scrut : Expr) :
    TermElabM Expr := do
  let resultTy := mkApp (Lean.mkConst ``Option [0]) target.payloadTy
  let motive ← withLocalDeclD `s plan.sumTy fun s => mkLambdaFVars #[s] resultTy
  let mut args : Array Expr := #[motive, scrut]
  for (cname, _) in plan.ctors do
    let some (.ctorInfo cinfo) := (← getEnv).find? cname
      | throwError "proto_msg: missing constructor info for '{cname}'"
    let branch ← forallTelescope cinfo.type fun xs _ => do
      let res :=
        if cname == target.ctorName then
          mkAppN (Lean.mkConst ``Option.some [0]) #[target.payloadTy, xs[0]!]
        else
          mkApp (Lean.mkConst ``Option.none [0]) target.payloadTy
      mkLambdaFVars xs res
    args := args.push branch
  pure (mkAppN (Lean.mkConst (Name.mkStr plan.indName "casesOn")
    [Level.succ Level.zero]) args)

private def mkOneofExtract (plan : OneofPlan) (member : OneofMemberPlan) (scrut : Expr) :
    TermElabM Expr := do
  if !plan.optional then
    mkSumExtract plan member scrut
  else
    let noneBranch := mkApp (Lean.mkConst ``Option.none [0]) member.payloadTy
    let someBranch ← withLocalDeclD `v plan.sumTy fun v => do
      let body ← mkSumExtract plan member v
      mkLambdaFVars #[v] body
    mkOptionCasesOn plan.sumTy
      (mkApp (Lean.mkConst ``Option [0]) member.payloadTy) scrut noneBranch someBranch

private def entryNum : EntryPlan → Nat
  | .plain num _ _ => num
  | .oneof num _ _ => num

private def entryFieldTy : EntryPlan → Expr
  | .plain _ shape _ => fieldTyExprOf shape
  | .oneof _ plan member =>
      match member.kind with
      | .scalar st =>
          mkApp2 (Lean.mkConst ``FieldTy.oneof) (mkNatLit plan.group)
            (mkApp (Lean.mkConst ``MemberTy.scalar) (scalarTyExpr st))
      | .message α inst =>
          mkApp2 (Lean.mkConst ``FieldTy.oneof) (mkNatLit plan.group)
            (mkApp (Lean.mkConst ``MemberTy.message) (schemaFieldsOf α inst))

private def entrySlot (x : Expr) : EntryPlan → TermElabM Expr
  | .plain _ shape projFn => pure (slotExprOf shape (mkApp (Lean.mkConst projFn) x))
  | .oneof _ plan member => do
      let fieldVal := mkApp (Lean.mkConst plan.projFn) x
      let opt ← mkOneofExtract plan member fieldVal
      match member.kind with
      | .scalar st =>
          pure (mkAppN (Lean.mkConst ``oneofScalarSlot)
            #[mkNatLit plan.group, scalarTyExpr st, opt])
      | .message α inst =>
          pure (mkAppN (Lean.mkConst ``oneofMessageSlot)
            #[mkNatLit plan.group, α, inst, opt])

private def oneofDecoderExpr (plan : OneofPlan) (mVar : Expr) : TermElabM Expr := do
  let sumTy := plan.sumTy
  let noneSum := mkApp (Lean.mkConst ``Option.none [0]) sumTy
  let mut state := mkAppN (Lean.mkConst ``Option.some [0])
    #[mkApp (Lean.mkConst ``Option [0]) sumTy, noneSum]
  for member in plan.members do
    let dec ← match member.kind with
      | .scalar st =>
          pure (mkAppN (Lean.mkConst ``decodeOptionalField)
            #[scalarTyExpr st, mkNatLit member.num, mVar])
      | .message α inst =>
          pure (mkAppN (Lean.mkConst ``decodeMessageField)
            #[α, inst, mkNatLit member.num, mVar])
    let ctorFn ← withLocalDeclD `v member.payloadTy fun v => do
        let body := mkApp (Lean.mkConst member.ctorName) v
        mkLambdaFVars #[v] body
    state := mkAppN (Lean.mkConst ``oneofStep)
      #[sumTy, member.payloadTy, ctorFn, state, dec]
  if plan.optional then
    pure state
  else
    pure (mkAppN (Lean.mkConst ``oneofFinishRequired) #[sumTy, state])

/-- Add `structName.schema` and the `Proto` instance for an existing structure,
from field specs (plain fields and oneof groups).  This is the work behind
`proto_msg`; `schema%` also calls it after generating the structures. -/
def addProtoMsg (structName : Name) (specs : Array ProtoFieldSpec) :
    CommandElabM Unit := do
  let schemaName : Name := Name.str structName "schema"
  let instName : Name := Name.str structName "instProto"
  let terms ← liftTermElabM do
    let env ← getEnv
    let some sinfo := getStructureInfo? env structName
      | throwError "proto_msg: '{structName}' is not a structure"
    let mut plans : Array FieldPlan := #[]
    for spec in specs do
      let fname := match spec with
        | .plain name _ _ => name
        | .oneof name _ _ => name
      let some fi := sinfo.fieldInfo.find? (fun fi => fi.fieldName == fname)
        | throwError "proto_msg: '{structName}' has no field '{fname}'"
      let projTy ← inferType (Lean.mkConst fi.projFn)
      let valTy ← forallTelescope projTy fun xs body => do
        if body.hasAnyFVar (fun fv => xs.any (fun x => x.fvarId! == fv)) then
          throwError "proto_msg: field '{fname}': dependent field types are not supported"
        pure body
      match spec with
      | .plain _ num override =>
          let shape ← classifyField fname valTy override
          plans := plans.push (.plain fname num shape fi.projFn valTy)
      | .oneof _ group members =>
          let plan ← planOneof fname group members fi.projFn valTy
          plans := plans.push (.oneof plan valTy)
    let mut entries : Array EntryPlan := #[]
    for p in plans do
      match p with
      | .plain _ num shape projFn _ => entries := entries.push (.plain num shape projFn)
      | .oneof plan _ =>
          for m in plan.members do
            entries := entries.push (.oneof m.num plan m)
    let sorted := entries.toList.mergeSort (fun a b => entryNum a < entryNum b)
    -- `toStruct` spine and the schema field list, built together so both use
    -- exactly the same `FieldTy` expressions
    let rec buildStruct (x : Expr) : List EntryPlan → TermElabM (Expr × Expr)
      | [] => pure (Lean.mkConst ``Struct.nil, mkSchemaList [])
      | p :: rest => do
          let (restSpine, restSchema) ← buildStruct x rest
          let tyE := entryFieldTy p
          let slot ← entrySlot x p
          let spine := mkAppN (Lean.mkConst ``Struct.cons)
            #[mkNatLit (entryNum p), tyE, restSchema, slot, restSpine]
          let schema := mkApp3 (Lean.mkConst ``List.cons [0]) pairTy
            (mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``Nat) (Lean.mkConst ``FieldTy)
              (mkNatLit (entryNum p)) tyE)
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
    let ofMsgTerm ← withLocalDeclD `m (Lean.mkConst ``Msg) fun mVar => do
      let rec chain (pending : List (Name × Expr)) (acc : List (Name × Expr)) :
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
        | (fn, vty) :: rest =>
            let dec ← match plans.toList.find? (fun p =>
                match p with
                | .plain name _ _ _ _ => name == fn
                | .oneof plan _ => plan.fieldName == fn) with
              | some (.plain _ num shape _ _) => pure (decoderExprOf shape num mVar)
              | some (.oneof plan _) => oneofDecoderExpr plan mVar
              | none => throwError "proto_msg: internal error: no plan for field '{fn}'"
            withLocalDeclD fn vty fun v => do
              let body ← chain rest ((fn, v) :: acc)
              let lam ← mkLambdaFVars #[v] body
              let optStructTy := mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst structName)
              let noneBranch := mkApp (Lean.mkConst ``Option.none [0]) (Lean.mkConst structName)
              mkOptionCasesOn vty optStructTy dec noneBranch lam
      let pending := declOrder.map fun fn =>
        match plans.toList.find? (fun p =>
            match p with
            | .plain name _ _ _ _ => name == fn
            | .oneof plan _ => plan.fieldName == fn) with
        | some p => (fn, match p with | .plain _ _ _ _ vty => vty | .oneof _ vty => vty)
        | none => (fn, Lean.mkConst ``Nat)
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
      let mut rawSpecs : Array ProtoFieldSpec := #[]
      for it in items do
        rawSpecs := rawSpecs.push (← parseFieldItem it)
      let mut specs : Array ProtoFieldSpec := #[]
      let mut groupIdx := 0
      let mut usedNums : Array Nat := #[]
      let mut seenFields : Array Name := #[]
      for spec in rawSpecs do
        let fname := match spec with
          | .plain name _ _ => name
          | .oneof name _ _ => name
        if seenFields.contains fname then
          throwError "proto_msg: field '{fname}' is listed twice"
        seenFields := seenFields.push fname
        unless info.fieldNames.contains fname do
          throwError "proto_msg: '{structName}' has no field '{fname}'"
        match spec with
        | .plain _ num _ =>
            if num < 1 || 2 ^ 29 ≤ num then
              throwError "proto_msg: field '{fname}': field number {num} out of range (1 ≤ n < 2^29)"
            if usedNums.contains num then
              throwError "proto_msg: field number {num} is used twice"
            usedNums := usedNums.push num
            specs := specs.push spec
        | .oneof _ _ members =>
            if members.isEmpty then
              throwError "proto_msg: field '{fname}': a oneof must have at least one member"
            let mut seenCtors : Array Name := #[]
            for m in members do
              if seenCtors.contains m.ctor then
                throwError "proto_msg: field '{fname}': constructor '{m.ctor}' is listed twice"
              seenCtors := seenCtors.push m.ctor
              if m.num < 1 || 2 ^ 29 ≤ m.num then
                throwError "proto_msg: field '{fname}': field number {m.num} out of range (1 ≤ n < 2^29)"
              if usedNums.contains m.num then
                throwError "proto_msg: field number {m.num} is used twice"
              usedNums := usedNums.push m.num
            specs := specs.push (.oneof fname groupIdx members)
            groupIdx := groupIdx + 1
      for fn in info.fieldNames do
        unless seenFields.contains fn do
          throwError "proto_msg: field '{fn}' of '{structName}' has no number; every field must \
            be listed in `proto_msg`"
      addProtoMsg structName specs
  | _ => throwError "proto_msg: malformed command"

end CanonicalProto
