/-
  Canonical Protobuf: `schema%` notation.

  Lets a schema be written directly in proto3 source syntax inside a Lean term:

  ```lean
  def personSchema : Schema := schema% "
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

mutual
private partial def schemaToExpr (s : Schema) : Expr :=
  let natTy := mkConst ``Nat
  let fieldTyTy := mkConst ``FieldTy
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy fieldTyTy
  let cons := mkApp (mkConst ``List.cons [0]) pairTy
  let nil := mkApp (mkConst ``List.nil [0]) pairTy
  s.foldr (init := nil) fun (p : Nat × FieldTy) acc =>
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) natTy fieldTyTy
      (mkNatLit p.1) (fieldTyToExpr p.2)
    mkApp2 cons pair acc

private partial def fieldTyToExpr : FieldTy → Expr
  | .scalar st => mkApp (mkConst ``FieldTy.scalar) (scalarTyToExpr st)
  | .message s => mkApp (mkConst ``FieldTy.message) (schemaToExpr s)
  | .repeated t => mkApp (mkConst ``FieldTy.repeated) (fieldTyToExpr t)
  | .optional st => mkApp (mkConst ``FieldTy.optional) (scalarTyToExpr st)
end

/-- `schema% "..."` parses a single-message schema source. -/
elab "schema% " s:str : term => do
  match parseSchema s.getString with
  | .ok sch => return schemaToExpr sch
  | .error msg => throwError "schema%: {msg}"

/-- `schema% Name "..."` parses a schema source and selects message `Name`. -/
elab "schema% " n:ident s:str : term => do
  match parseMessage s.getString n.getId.toString with
  | .ok sch => return schemaToExpr sch
  | .error msg => throwError "schema%: {msg}"

end CanonicalProto
