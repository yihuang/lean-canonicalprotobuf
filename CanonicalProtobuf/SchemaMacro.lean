/-
  Canonical Protobuf: `schema%` notation.

  Lets a schema be written directly in proto3 source syntax inside a Lean term:

  ```lean
  def personSchema : CanonicalSchema := schema% "
  message Person {
    string name = 1;
    int32  id   = 2;
    repeated uint32 scores = 3;
  }
  "
  ```

  The source is parsed at elaboration time; parse errors are reported as Lean
  errors at the `schema%` term.  With several top-level messages, name the root:
  `schema% Person "..."`.

  A field type that is not declared in the source is resolved as a Lean
  identifier of type `CanonicalSchema`, so existing schemas can be reused as
  nested message types:

  ```lean
  def peopleSchema : CanonicalSchema := schema% "
  message People {
    repeated personSchema people = 1;
  }
  "
  ```
-/
import Lean
import CanonicalProtobuf.SchemaSource

namespace CanonicalProto

open Lean Elab

private def scalarTyToExpr : ScalarTy → Expr
  | .int32 => mkConst ``ScalarTy.int32
  | .int64 => mkConst ``ScalarTy.int64
  | .uint32 => mkConst ``ScalarTy.uint32
  | .uint64 => mkConst ``ScalarTy.uint64
  | .sint32 => mkConst ``ScalarTy.sint32
  | .sint64 => mkConst ``ScalarTy.sint64
  | .fixed32 => mkConst ``ScalarTy.fixed32
  | .fixed64 => mkConst ``ScalarTy.fixed64
  | .sfixed32 => mkConst ``ScalarTy.sfixed32
  | .sfixed64 => mkConst ``ScalarTy.sfixed64
  | .bool => mkConst ``ScalarTy.bool
  | .enum => mkConst ``ScalarTy.enum
  | .string => mkConst ``ScalarTy.string
  | .bytes => mkConst ``ScalarTy.bytes
  | .uvarint => mkConst ``ScalarTy.uvarint

private def natTypeExpr : Expr := mkConst ``Nat

private def fieldTyTypeExpr : Expr := mkConst ``FieldTy

private def pairTypeExpr : Expr :=
  mkApp2 (mkConst ``Prod [0, 0]) natTypeExpr fieldTyTypeExpr

private def canonicalSchemaTypeExpr : Expr := mkConst ``CanonicalSchema

private def schemaFieldsExpr (e : Expr) : Expr :=
  mkApp (mkConst ``CanonicalSchema.fields) e

private def nameFromParts (parts : List String) : Name :=
  parts.foldl (fun acc s => Name.mkStr acc s) Name.anonymous

private def elabExternalSchema (parts : List String) : TermElabM Expr := do
  let ident := mkIdent (nameFromParts parts)
  match ← Lean.Elab.Term.commitIfNoErrors? <|
      Lean.Elab.Term.elabTermEnsuringType ident.raw (some canonicalSchemaTypeExpr) with
  | some e => pure e
  | none =>
      throwError s!"schema%: unknown type '{String.intercalate "." parts}' (not declared in the schema source and not a Lean `CanonicalSchema`)"

mutual
private partial def schemaExprToRawExpr : SchemaExpr → TermElabM Expr
  | [] => pure (mkApp (mkConst ``List.nil [0]) pairTypeExpr)
  | (n, ty) :: rest => do
      let tail ← schemaExprToRawExpr rest
      let headTy ← schemaTyToExpr ty
      let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) natTypeExpr fieldTyTypeExpr
        (mkNatLit n) headTy
      pure (mkApp3 (mkConst ``List.cons [0]) pairTypeExpr pair tail)

private partial def schemaTyToExpr : SchemaTy → TermElabM Expr
  | .scalar st => pure (mkApp (mkConst ``FieldTy.scalar) (scalarTyToExpr st))
  | .message fields => do
      let s ← schemaExprToRawExpr fields
      pure (mkApp (mkConst ``FieldTy.message) s)
  | .repeated t => do
      let e ← elemTyToExpr t
      pure (mkApp (mkConst ``FieldTy.repeated) e)
  | .optional st => pure (mkApp (mkConst ``FieldTy.optional) (scalarTyToExpr st))
  | .external parts => do
      let s ← elabExternalSchema parts
      pure (mkApp (mkConst ``FieldTy.message) (schemaFieldsExpr s))

private partial def elemTyToExpr : SchemaTy → TermElabM Expr
  | .scalar st => pure (mkApp (mkConst ``ElemTy.scalar) (scalarTyToExpr st))
  | .message fields => do
      let s ← schemaExprToRawExpr fields
      pure (mkApp (mkConst ``ElemTy.message) s)
  | .repeated _ =>
      throwError "schema%: repeated fields cannot have repeated elements"
  | .optional _ =>
      throwError "schema%: optional fields cannot be repeated elements"
  | .external parts => do
      let s ← elabExternalSchema parts
      pure (mkApp (mkConst ``ElemTy.message) (schemaFieldsExpr s))
end

/-- Elaborate a schema expression into a `CanonicalSchema` by proving
`Schema.wf` with `simp`; nested and external schemas supply their own
well-formedness proofs via `CanonicalSchema.wf`. -/
private def schemaExprToExpr (expr : SchemaExpr) : TermElabM Expr := do
  let fields ← schemaExprToRawExpr expr
  let wfType := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp (mkConst ``Schema.wf) fields) (mkConst ``Bool.true)
  let proof ← Lean.Elab.Term.commitIfNoErrors? <|
      Lean.Elab.Term.elabTermEnsuringType
        (← `(by simp [Schema.wf, FieldTy.wf, ElemTy.wf, CanonicalSchema.wf])) (some wfType)
  match proof with
  | some p => pure (mkApp2 (mkConst ``CanonicalSchema.mk) fields p)
  | none => throwError "schema%: schema is not well formed"

/-- `schema% "..."` parses a single-message schema source. -/
elab "schema% " s:str : term => do
  match parseSchemaExpr s.getString with
  | .ok expr => schemaExprToExpr expr
  | .error msg => throwError "schema%: {msg}"

/-- `schema% Name "..."` parses a schema source and selects message `Name`. -/
elab "schema% " n:ident s:str : term => do
  match parseMessageExpr s.getString n.getId.toString with
  | .ok expr => schemaExprToExpr expr
  | .error msg => throwError "schema%: {msg}"

end CanonicalProto
