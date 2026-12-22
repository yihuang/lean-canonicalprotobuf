/-
  Canonical Protobuf: the `schema%` command.

  Lets a schema be written directly in proto3 source syntax inside a Lean file,
  and generates the Lean declarations for it:

  ```lean
  schema% "
  message Friend { string name = 1; int32 id = 2; }
  message Person {
    string          name   = 1;
    int32           id     = 2;
    repeated uint32 scores = 3;
    optional string email  = 4;
    Friend          friend = 5;
  }
  "
  ```

  For every message the source declares:

  * a `structure` with the proto field names, host-typed fields and proto3
    default values
    (`string` → `String`, `repeated T` → `List …`, `optional int32` and
    message fields → `Option …`; `Bytes` for `bytes`; `Int32` for enums),
    deriving `Repr, Inhabited`;
  * `Name.schema : CanonicalSchema` and the `Proto Name` instance — the same
    declarations `proto_msg` adds, so `Proto.toBytes`/`Proto.ofBytes` apply.

  Nested messages become structures under the enclosing message's name
  (`Outer.Inner`).  Messages are declared in dependency order, so a message may
  reference one declared later in the source.  A type name that is not declared
  in the source is resolved as a Lean type with a `Proto` instance (which must
  also be `Repr` and `Inhabited`).

  The pure parsers `parseSchema`/`parseMessage` in `SchemaSource.lean` remain
  available for obtaining a `CanonicalSchema` value without generating
  declarations.
-/
import Lean
import CanonicalProtobuf.SchemaSource
import CanonicalProtobuf.ProtoMsg

namespace CanonicalProto

open Lean Elab Command Term Meta

syntax (name := schemaCmd) "schema% " str : command

/-! ### Rendering a message as Lean source -/

private def identText (s : String) : String := s!"«{s}»"

private def pathText (parts : List String) : String :=
  String.intercalate "." (parts.map identText)

/-- The Lean host type for a proto scalar type (the `Host` instances,
spelled for generated source). -/
private def scalarTyText : ScalarTy → String
  | .int32 | .sint32 | .enum => "Int32"
  | .int64 | .sint64 => "Int64"
  | .uint32 | .fixed32 | .sfixed32 => "UInt32"
  | .uint64 | .fixed64 | .sfixed64 => "UInt64"
  | .bool => "Bool"
  | .string => "String"
  | .bytes => "CanonicalProto.Bytes"
  | .uvarint => "Nat"

/-- The proto3 default value for a host type, spelled for generated source. -/
private def scalarDefaultText : ScalarTy → String
  | .string => "\"\""
  | .bool => "false"
  | .bytes => "ByteArray.empty"
  | _ => "0"

/-- The element type of a field (`Option`/`List` are added by `fieldTypeText`). -/
private def elemTyText (f : SourceField) : String :=
  match f.ty with
  | .scalar st => scalarTyText st
  | .enum _ => scalarTyText .enum
  | .message p => pathText p
  | .external parts => pathText parts

/-- The Lean type of a generated structure's field: plain scalars are bare
(their default is omitted), `optional` scalars are `Option`, repeated fields are
`List`, and message fields are `Option` (proto3 message presence). -/
private def fieldTypeText (f : SourceField) : String :=
  let elem := elemTyText f
  if f.repeated then s!"List {elem}"
  else if f.optional then s!"Option {elem}"
  else match f.ty with
    | .message _ | .external _ => s!"Option {elem}"
    | _ => elem

private def fieldDefaultText (f : SourceField) : String :=
  if f.repeated then "[]"
  else if f.optional then "none"
  else match f.ty with
    | .scalar st => scalarDefaultText st
    | .enum _ => scalarDefaultText .enum
    | .message _ | .external _ => "none"

private def indexed {α : Type} (xs : List α) : List (Nat × α) :=
  let rec go (i : Nat) : List α → List (Nat × α)
    | [] => []
    | x :: rest => (i, x) :: go (i + 1) rest
  go 0 xs

private def oneofTypeName (gname : String) : String := gname ++ "_oneof"

private def oneofInductiveText (m : SourceMessage) (idx : Nat) (gname : String) : String :=
  let members := m.fields.filter (fun f => f.group == some idx)
  let declName := pathText (m.path ++ [oneofTypeName gname])
  let ctors := members.map fun f =>
    s!"  | {identText f.name} (_v : {elemTyText f})"
  let lines := ctors ++ ["  deriving Repr, Inhabited"]
  s!"inductive {declName} where\n{String.intercalate "\n" lines}\n"

private def structText (m : SourceMessage) : String :=
  let declName := pathText m.path
  let plain := (m.fields.filter (fun f => f.group.isNone)).map fun f =>
    (f.num, s!"  {identText f.name} : {fieldTypeText f} := {fieldDefaultText f}")
  let oneofFields := (indexed m.oneofs).map fun (idx, gname) =>
    let firstNum := (m.fields.find? (fun f => f.group == some idx)).map (·.num) |>.getD 0
    (firstNum, s!"  {identText gname} : Option {pathText (m.path ++ [oneofTypeName gname])} := none")
  let fields := (plain ++ oneofFields).mergeSort (fun a b => a.1 < b.1) |>.map Prod.snd
  let lines := fields ++ ["  deriving Repr, Inhabited"]
  s!"structure {declName} where\n{String.intercalate "\n" lines}\n"

private def overrideOf (f : SourceField) : Option ScalarTy :=
  match f.ty with
  | .scalar st => some st
  | .enum _ => some .enum
  | .message _ | .external _ => none

/-- The protobuf metadata handed to `addProtoMsg`: plain fields and oneof
groups (constructor names, numbers, and proto scalar overrides). -/
private def metaOf (m : SourceMessage) : Array ProtoFieldSpec :=
  let plain := (m.fields.filter (fun f => f.group.isNone)).map fun f =>
    ProtoFieldSpec.plain (Name.mkSimple f.name) f.num (overrideOf f)
  let oneofs := (indexed m.oneofs).map fun (idx, gname) =>
    let members := (m.fields.filter (fun f => f.group == some idx)).map fun f =>
      { ctor := Name.mkSimple f.name, num := f.num, override := overrideOf f : ProtoMemberSpec }
    ProtoFieldSpec.oneof (Name.mkSimple gname) idx members
  (plain ++ oneofs).toArray

/-- Check that an external type name resolves to a Lean type with the instances
the generated structure needs (`Proto` for the codec, `Repr`/`Inhabited` for the
deriving clause). -/
private def checkExternal (msgPath : List String) (f : SourceField) (parts : List String) :
    CommandElabM Unit := do
  let msgName := String.intercalate "." msgPath
  let name ← liftCoreM <|
    try realizeGlobalConstNoOverload (mkIdent (parts.foldl Name.str Name.anonymous))
    catch _ => throwError "schema%: message '{msgName}': field '{f.name}': unknown type \
      '{String.intercalate "." parts}'"
  liftTermElabM do
    let ty := Lean.mkConst name
    let _ ← try synthInstance (Lean.mkApp (Lean.mkConst ``Proto) ty)
        catch _ => throwError "schema%: message '{msgName}': field '{f.name}': external type \
        '{String.intercalate "." parts}' has no `Proto` instance (declare it with `proto_msg` or `schema%`)"
    let _ ← try synthInstance (Lean.mkApp (Lean.mkConst ``Repr [0]) ty)
        catch _ => throwError "schema%: message '{msgName}': field '{f.name}': external type \
        '{String.intercalate "." parts}' needs a `Repr` instance (generated structures derive `Repr`)"
    let _ ← try synthInstance (Lean.mkApp (Lean.mkConst ``Inhabited [1]) ty)
        catch _ => throwError "schema%: message '{msgName}': field '{f.name}': external type \
        '{String.intercalate "." parts}' needs an `Inhabited` instance (generated structures derive `Inhabited`)"

/-! ### The command -/

@[command_elab schemaCmd]
private def elabSchemaCmd : CommandElab := fun stx => do
  match stx with
  | `(schema% $s:str) => do
      let src := s.getString
      match parseSourceMessages src with
      | .error msg => throwError "schema%: {msg}"
      | .ok msgs => do
          let ns ← getCurrNamespace
          for m in msgs do
            -- the generated `Name.schema` / `Name.instProto` declarations must
            -- not collide with a field of the structure
            for f in m.fields do
              if f.name == "schema" || f.name == "instProto" then
                throwError "schema%: message '{String.intercalate "." m.path}': field name \
                  '{f.name}' collides with the generated declaration `{f.name}`; rename the field"
            for gname in m.oneofs do
              if gname == "schema" || gname == "instProto" then
                throwError "schema%: message '{String.intercalate "." m.path}': oneof name \
                  '{gname}' collides with the generated declaration `{gname}`; rename the oneof"
              let typeName := oneofTypeName gname
              let oneofPath := m.path ++ [typeName]
              let clash :=
                msgs.any (fun x =>
                  x.path == oneofPath ||
                  x.oneofs.any fun h =>
                    x.path ++ [oneofTypeName h] == oneofPath &&
                      !(x.path == m.path && h == gname)) ||
                m.fields.any (fun f => f.name == typeName)
              if clash then
                throwError "schema%: message '{String.intercalate "." m.path}': oneof '{gname}' \
                  collides with a generated type name"
            for f in m.fields do
              match f.ty with
              | .external parts => checkExternal m.path f parts
              | _ => pure ()
            let env ← getEnv
            let texts := (indexed m.oneofs).map (fun (idx, gname) => oneofInductiveText m idx gname) ++ [structText m]
            for text in texts do
              let cmdStx ← liftCoreM <|
                match Parser.runParserCategory env `command text "<schema%>" with
                | .ok stx => pure stx
                | .error msg => throwError "schema%: {msg}"
              elabCommand cmdStx
            let structName := m.path.foldl (fun acc p => Name.str acc p) ns
            addProtoMsg structName (metaOf m)
  | _ => throwError "schema%: malformed command"

end CanonicalProto
