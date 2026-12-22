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

private def structText (m : SourceMessage) : String :=
  let declName := pathText m.path
  let fields := m.fields.map fun f =>
    s!"  {identText f.name} : {fieldTypeText f} := {fieldDefaultText f}"
  let lines := fields ++ ["  deriving Repr, Inhabited"]
  s!"structure {declName} where\n{String.intercalate "\n" lines}\n"

/-- The protobuf metadata handed to `addProtoMsg`: numbers, and the proto scalar
type for scalar/enum fields (`none` for message fields, whose type is not
ambiguous). -/
private def metaOf (m : SourceMessage) : Array (Name × Nat × Option ScalarTy) :=
  m.fields.toArray.map fun f =>
    let override : Option ScalarTy :=
      match f.ty with
      | .scalar st => some st
      | .enum _ => some .enum
      | .message _ | .external _ => none
    (Name.mkSimple f.name, f.num, override)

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
            for f in m.fields do
              match f.ty with
              | .external parts => checkExternal m.path f parts
              | _ => pure ()
            let env ← getEnv
            let text := structText m
            let structStx ← liftCoreM <|
              match Parser.runParserCategory env `command text "<schema%>" with
              | .ok stx => pure stx
              | .error msg => throwError "schema%: {msg}"
            elabCommand structStx
            let structName := m.path.foldl (fun acc p => Name.str acc p) ns
            addProtoMsg structName (metaOf m)
  | _ => throwError "schema%: malformed command"

end CanonicalProto
