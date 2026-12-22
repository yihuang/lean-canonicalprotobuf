/-
  Canonical Protobuf: schema source syntax.

  A small, dependency-free parser for the proto3 subset that this codec can
  represent.  The source language is meant to be read directly:

  ```proto
  syntax = "proto3";

  message Friend {
    string name = 1;
    int32  id   = 2;
  }

  message Person {
    string          name   = 1;
    int32           id     = 2;
    repeated uint32 scores = 3;   // packed
    optional int32  age    = 4;   // explicit presence, ever encoded
    Friend          friend = 5;
    repeated string tags   = 6;   // one occurrence per element
  }
  ```

  A field type is a scalar (`int32`, `uint32`, ... `bool`, `string`, `bytes`),
  a message, or an enum.  `float` and `double` are accepted as aliases for their
  raw IEEE-754 bit patterns `fixed32` and `fixed64`.  Fields may appear in any
  order; the parsed schema sorts them by field number (which is what
  `Schema.wf` requires and what the encoder emits).

  A type name that is not declared in the source is kept as a `.external`
  reference in `SchemaExpr`; `parseSchema`/`parseMessage` reject it, while
  `parseSourceMessages` (the input of the `schema%` command) keeps declared
  message references by path and resolves undeclared names as Lean types with a
  `Proto` instance.  `parseSchema`/`parseMessage` return a `CanonicalSchema`, a
  schema bundled with its `Schema.wf` proof, so callers receive the
  well-formedness constraint at the type level instead of re-checking it.

  Deliberately unsupported, matching the model: maps, `oneof`, groups,
  extensions, imports, `required`, and recursive message types (a `Schema` is a
  finite tree, so a message cannot contain itself).  `reserved`, `package` and
  file/message-level `option` statements are accepted and ignored; field
  options `deprecated` and `json_name` are ignored, `packed = true` is accepted
  on packable repeated scalars, and `packed = false` is rejected because
  canonical form always packs.
-/
import CanonicalProtobuf.Model

namespace CanonicalProto

/-! ### Lexer -/

private inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | str (s : String)
  | sym (c : Char)
deriving Repr, BEq

private def Tok.describe : Tok → String
  | .ident s => s!"identifier '{s}'"
  | .num n => s!"number {n}"
  | .str s => s!"string \"{s}\""
  | .sym c => s!"'{c}'"

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'

private def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def isSymChar (c : Char) : Bool :=
  c == '-' || c == '=' || c == ';' || c == '{' || c == '}' ||
  c == '[' || c == ']' || c == ',' || c == '.' || c == '<' || c == '>'

private partial def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipLineComment rest

private partial def skipBlockComment : List Char → Except String (List Char)
  | [] => .error "unterminated block comment"
  | '*' :: '/' :: rest => .ok rest
  | _ :: rest => skipBlockComment rest

private partial def takeString : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "unterminated string literal"
  | '"' :: rest, acc => .ok (String.ofList acc.reverse, rest)
  | '\\' :: c :: rest, acc =>
      let ch := match c with
        | 'n' => '\n'
        | 't' => '\t'
        | 'r' => '\r'
        | '\\' => '\\'
        | '"' => '"'
        | other => other
      takeString rest (ch :: acc)
  | '\\' :: [], _ => .error "unterminated escape in string literal"
  | c :: rest, acc => takeString rest (c :: acc)

private partial def takeIdent : List Char → List Char → List Char × List Char
  | c :: rest, acc =>
      if isIdentChar c then takeIdent rest (c :: acc) else (acc.reverse, c :: rest)
  | [], acc => (acc.reverse, [])

private partial def takeDigits : List Char → List Char → List Char × List Char
  | c :: rest, acc =>
      if c.isDigit then takeDigits rest (c :: acc) else (acc.reverse, c :: rest)
  | [], acc => (acc.reverse, [])

private partial def lexTokens : List Char → Except String (List Tok)
  | [] => .ok []
  | c :: rest =>
      if c.isWhitespace then lexTokens rest
      else if c == '/' then
        match rest with
        | '/' :: r => lexTokens (skipLineComment r)
        | '*' :: r =>
            match skipBlockComment r with
            | .ok r => lexTokens r
            | .error e => .error e
        | _ => .error "unexpected '/' (comments start with // or /*)"
      else if isIdentStart c then do
        let (name, r) := takeIdent rest [c]
        let toks ← lexTokens r
        .ok (.ident (String.ofList name) :: toks)
      else if c.isDigit then
        let (digits, r) := takeDigits rest [c]
        match String.toNat? (String.ofList digits) with
        | some n => do
            let toks ← lexTokens r
            .ok (.num n :: toks)
        | none => .error s!"invalid number '{String.ofList digits}'"
      else if c == '"' then do
        let (s, r) ← takeString rest []
        let toks ← lexTokens r
        .ok (.str s :: toks)
      else if isSymChar c then do
        let toks ← lexTokens rest
        .ok (.sym c :: toks)
      else
        .error s!"unexpected character '{c}'"

/-! ### Parser -/

private inductive Label where
  | plain
  | repeated
  | optional
deriving Repr, BEq

private inductive TyAst where
  | scalar (st : ScalarTy)
  | named (parts : List String)
deriving Repr

private structure FieldAst where
  name : String
  label : Label
  ty : TyAst
  num : Nat
  /-- `[packed = true]` was written explicitly. -/
  packed : Bool
deriving Repr

private inductive Decl where
  | message (name : String) (fields : List FieldAst) (nested : List Decl)
  | enum (name : String) (values : List (String × Int))
deriving Repr

private def scalarOfName? : String → Option ScalarTy
  | "int32" => some .int32
  | "int64" => some .int64
  | "uint32" => some .uint32
  | "uint64" => some .uint64
  | "sint32" => some .sint32
  | "sint64" => some .sint64
  | "fixed32" => some .fixed32
  | "fixed64" => some .fixed64
  | "sfixed32" => some .sfixed32
  | "sfixed64" => some .sfixed64
  | "bool" => some .bool
  | "string" => some .string
  | "bytes" => some .bytes
  | "float" => some .fixed32
  | "double" => some .fixed64
  | _ => none

private abbrev P (α : Type) := List Tok → Except String (α × List Tok)

private def describeNext : List Tok → String
  | [] => "end of input"
  | t :: _ => t.describe

private def expectSym (c : Char) : P Unit
  | Tok.sym c' :: ts =>
      if c == c' then .ok ((), ts)
      else .error s!"expected '{c}', found '{c'}'"
  | ts => .error s!"expected '{c}', found {describeNext ts}"

private def expectIdent : P String
  | Tok.ident s :: ts => .ok (s, ts)
  | ts => .error s!"expected an identifier, found {describeNext ts}"

private def expectNum : P Nat
  | Tok.num n :: ts => .ok (n, ts)
  | ts => .error s!"expected a number, found {describeNext ts}"

private def expectStr : P String
  | Tok.str s :: ts => .ok (s, ts)
  | ts => .error s!"expected a string literal, found {describeNext ts}"

private partial def skipToSemi : List Tok → Except String (List Tok)
  | [] => .error "expected ';' (unexpected end of input)"
  | Tok.sym ';' :: ts => .ok ts
  | _ :: ts => skipToSemi ts

private partial def dottedRest (acc : List String) : List Tok → Except String (List String × List Tok)
  | Tok.sym '.' :: Tok.ident s :: ts => dottedRest (s :: acc) ts
  | Tok.sym '.' :: ts => .error s!"expected an identifier after '.', found {describeNext ts}"
  | ts => .ok (acc.reverse, ts)

private def parseDottedIdent : P (List String)
  | Tok.ident s :: ts => dottedRest [s] ts
  | ts => .error s!"expected a type name, found {describeNext ts}"

private partial def optionItems (acc : List (String × Tok)) :
    List Tok → Except String (List (String × Tok) × List Tok)
  | Tok.sym ']' :: ts => .ok (acc.reverse, ts)
  | [] => .error "unterminated field options (missing ']')"
  | ts =>
      match ts with
      | Tok.ident k :: Tok.sym '=' :: v :: rest =>
          match rest with
          | Tok.sym ',' :: rest' => optionItems ((k, v) :: acc) rest'
          | Tok.sym ']' :: rest' => .ok (((k, v) :: acc).reverse, rest')
          | _ => .error s!"expected ',' or ']' in field options, found {describeNext rest}"
      | _ => .error s!"malformed field option near {describeNext ts}"

private def parseFieldOptions : P (List (String × Tok))
  | Tok.sym '[' :: ts => optionItems [] ts
  | ts => .ok ([], ts)

private def labelOfName? : String → Option Label
  | "repeated" => some .repeated
  | "optional" => some .optional
  | _ => none

private def parseField : List Tok → Except String (FieldAst × List Tok)
  | ts => do
      let (label, ts) ← match ts with
        | Tok.ident "repeated" :: rest => .ok (Label.repeated, rest)
        | Tok.ident "optional" :: rest => .ok (Label.optional, rest)
        | Tok.ident "required" :: _ =>
            .error "'required' fields are not supported (proto3 has no required fields)"
        | _ => .ok (Label.plain, ts)
      let (ty, ts) ← match ts with
        | Tok.ident "map" :: _ => .error "map fields are not supported"
        | Tok.ident s :: rest =>
            match scalarOfName? s with
            | some st => .ok (TyAst.scalar st, rest)
            | none => do
                let (parts, rest') ← dottedRest [s] rest
                .ok (TyAst.named parts, rest')
        | ts => .error s!"expected a field type, found {describeNext ts}"
      let (name, ts) ← expectIdent ts
      let ((), ts) ← expectSym '=' ts
      let (num, ts) ← expectNum ts
      let (opts, ts) ← parseFieldOptions ts
      let (packed, _) ← opts.foldlM (init := (false, ())) fun (p, _) (k, v) => do
        match k with
        | "packed" =>
            match v with
            | Tok.ident "true" =>
                if label != Label.repeated then
                  .error s!"field '{name}': [packed = true] is only valid on repeated fields"
                else .ok (true, ())
            | Tok.ident "false" =>
                .error s!"field '{name}': [packed = false] is not supported (canonical repeated scalars are always packed)"
            | _ => .error s!"field '{name}': [packed] expects true or false, found {v.describe}"
        | "deprecated" => .ok (p, ())
        | "json_name" => .ok (p, ())
        | other => .error s!"field '{name}': unsupported field option '{other}'"
      let ((), ts) ← expectSym ';' ts
      .ok ({ name := name, label := label, ty := ty, num := num, packed := packed }, ts)

private partial def parseEnumBody (acc : List (String × Int)) :
    List Tok → Except String (List (String × Int) × List Tok)
  | Tok.sym '}' :: ts => .ok (acc.reverse, ts)
  | [] => .error "unexpected end of input inside enum body (missing '}')"
  | Tok.sym ';' :: ts => parseEnumBody acc ts
  | Tok.ident key :: ts => do
      let ((), ts) ← expectSym '=' ts
      let (neg, ts) ← match ts with
        | Tok.sym '-' :: rest => .ok (true, rest)
        | _ => .ok (false, ts)
      let (n, ts) ← expectNum ts
      let v : Int := if neg then -(Int.ofNat n) else Int.ofNat n
      let ((), ts) ← expectSym ';' ts
      parseEnumBody ((key, v) :: acc) ts
  | ts => .error s!"expected an enum value name, found {describeNext ts}"

private partial def checkEnumValues (name : String) :
    List (String × Int) → Except String Unit
  | [] => .ok ()
  | (n, v) :: rest => do
      if v < -(2 ^ 31 : Int) || (2 ^ 31 : Int) ≤ v then
        .error s!"enum '{name}': value '{n}' = {v} is out of int32 range"
      if rest.any (fun p => p.1 == n) then
        .error s!"enum '{name}': duplicate value name '{n}'"
      checkEnumValues name rest

private def parseEnumDecl : List Tok → Except String (Decl × List Tok)
  | ts => do
      let (name, ts) ← expectIdent ts
      let ((), ts) ← expectSym '{' ts
      let (vals, ts) ← parseEnumBody [] ts
      match vals with
      | [] => .error s!"enum '{name}' has no values"
      | (_, first) :: _ =>
          if first != 0 then
            .error s!"enum '{name}': the first value must be 0 in proto3"
          else do
            checkEnumValues name vals
            .ok (Decl.enum name vals, ts)

private partial def parseMessageBody (fields : List FieldAst) (nested : List Decl) :
    List Tok → Except String (List FieldAst × List Decl × List Tok)
  | Tok.sym '}' :: ts => .ok (fields.reverse, nested.reverse, ts)
  | [] => .error "unexpected end of input inside message body (missing '}')"
  | Tok.sym ';' :: ts => parseMessageBody fields nested ts
  | Tok.ident "reserved" :: ts => do
      let ts ← skipToSemi ts
      parseMessageBody fields nested ts
  | Tok.ident "option" :: ts => do
      let ts ← skipToSemi ts
      parseMessageBody fields nested ts
  | Tok.ident "message" :: ts => do
      let (nm, ts) ← expectIdent ts
      let ((), ts) ← expectSym '{' ts
      let (fs, ns, ts) ← parseMessageBody [] [] ts
      parseMessageBody fields (Decl.message nm fs ns :: nested) ts
  | Tok.ident "enum" :: ts => do
      let (d, ts) ← parseEnumDecl ts
      parseMessageBody fields (d :: nested) ts
  | ts => do
      let (f, ts) ← parseField ts
      parseMessageBody (f :: fields) nested ts

private partial def parseTopLevel (acc : List Decl) :
    List Tok → Except String (List Decl × List Tok)
  | [] => .ok (acc.reverse, [])
  | Tok.sym ';' :: ts => parseTopLevel acc ts
  | Tok.ident "syntax" :: ts => do
      let ((), ts) ← expectSym '=' ts
      let (s, ts) ← expectStr ts
      if s != "proto3" then
        .error s!"unsupported syntax '{s}' (only proto3 is supported)"
      let ((), ts) ← expectSym ';' ts
      parseTopLevel acc ts
  | Tok.ident "package" :: ts => do
      let ts ← skipToSemi ts
      parseTopLevel acc ts
  | Tok.ident "option" :: ts => do
      let ts ← skipToSemi ts
      parseTopLevel acc ts
  | Tok.ident "import" :: _ => .error "imports are not supported"
  | Tok.ident "message" :: ts => do
      let (nm, ts) ← expectIdent ts
      let ((), ts) ← expectSym '{' ts
      let (fs, ns, ts) ← parseMessageBody [] [] ts
      parseTopLevel (Decl.message nm fs ns :: acc) ts
  | Tok.ident "enum" :: ts => do
      let (d, ts) ← parseEnumDecl ts
      parseTopLevel (d :: acc) ts
  | ts => .error s!"expected a top-level declaration, found {describeNext ts}"

/-! ### Resolution to `Schema`

A `Schema` inlines nested message types, so declarations are first flattened to
fully-qualified names, then named field types are looked up from the innermost
enclosing scope outward (as in proto).  A cycle in the message reference graph
is rejected: the model's `Schema` is a finite tree. -/

private def declName : Decl → String
  | .message n _ _ => n
  | .enum n _ => n

private partial def flattenDecls (pre : List String) :
    List Decl → List (List String × Decl)
  | [] => []
  | d :: rest =>
      let path := pre ++ [declName d]
      let inner := match d with
        | .message _ _ ns => flattenDecls path ns
        | .enum _ _ => []
      (path, d) :: (inner ++ flattenDecls pre rest)

private partial def checkEnvUnique : List (List String × Decl) → Except String Unit
  | [] => .ok ()
  | (p, _) :: rest =>
      if rest.any (fun e => e.1 == p) then
        .error s!"duplicate declaration '{String.intercalate "." p}'"
      else checkEnvUnique rest

private partial def scopePrefixesAux (pre : List String) :
    List String → List (List String)
  | [] => [pre]
  | s :: rest => pre :: scopePrefixesAux (pre ++ [s]) rest

private def scopePrefixes (scope : List String) : List (List String) :=
  (scopePrefixesAux [] scope).reverse

private def resolveType (env : List (List String × Decl)) (scope : List String)
    (parts : List String) : Option (List String × Decl) :=
  let candidates := (scopePrefixes scope).map (fun pre => pre ++ parts)
  candidates.findSome? fun cand =>
    match env.find? (fun e => e.1 == cand) with
    | some (_, d) => some (cand, d)
    | none => none

private def validFieldNum (n : Nat) : Bool := decide (1 ≤ n) && decide (n < 2 ^ 29)

private partial def checkFields (msgName : String) : List FieldAst → Except String Unit
  | [] => .ok ()
  | f :: rest => do
      if !validFieldNum f.num then
        .error s!"message '{msgName}': field number {f.num} out of range 1 .. 2^29-1"
      if rest.any (fun g => g.num == f.num) then
        .error s!"message '{msgName}': duplicate field number {f.num}"
      if rest.any (fun g => g.name == f.name) then
        .error s!"message '{msgName}': duplicate field name '{f.name}'"
      checkFields msgName rest

private def insertField (f : FieldAst) : List FieldAst → List FieldAst
  | [] => [f]
  | g :: gs => if f.num ≤ g.num then f :: g :: gs else g :: insertField f gs

private def sortFields : List FieldAst → List FieldAst
  | [] => []
  | f :: fs => insertField f (sortFields fs)

/-- A parsed schema expression before external references are resolved.

Types declared in the source are inlined as `.message`; a type name that is
not declared in the source stays `.external` and can be resolved by the caller
as a Lean type with a `Proto` instance (for code generation) or rejected (for
`parseSchema`/`parseMessage`). -/
inductive SchemaTy where
  | scalar (st : ScalarTy)
  | message (fields : List (Nat × SchemaTy))
  | repeated (ty : SchemaTy)
  | optional (st : ScalarTy)
  | external (parts : List String)

/-- A parsed schema: numbered fields whose types may still contain `.external`
references. -/
abbrev SchemaExpr := List (Nat × SchemaTy)

private inductive ResolvedTy where
  | scalar (st : ScalarTy)
  | message (s : SchemaExpr)
  | external (parts : List String)

mutual
private partial def resolveMessage (env : List (List String × Decl))
    (visiting : List (List String)) (path : List String)
    (fields : List FieldAst) : Except String SchemaExpr := do
  checkFields (String.intercalate "." path) fields
  resolveFields env visiting path (sortFields fields)

private partial def resolveFields (env : List (List String × Decl))
    (visiting : List (List String)) (scope : List String) :
    List FieldAst → Except String SchemaExpr
  | [] => .ok []
  | f :: rest => do
      let ty ← resolveFieldTy env visiting scope f
      let tail ← resolveFields env visiting scope rest
      .ok ((f.num, ty) :: tail)

private partial def resolveFieldTy (env : List (List String × Decl))
    (visiting : List (List String)) (scope : List String)
    (f : FieldAst) : Except String SchemaTy := do
  let base : ResolvedTy ← match f.ty with
    | .scalar st => .ok (.scalar st)
    | .named parts =>
        match resolveType env scope parts with
        | none => .ok (.external parts)
        | some (_, .enum _ _) => .ok (.scalar .enum)
        | some (target, .message _ nfields _) =>
            if visiting.any (fun p => p == target) then
              .error s!"recursive message type '{String.intercalate "." target}' is not supported"
            else do
              let sch ← resolveMessage env (target :: visiting) target nfields
              .ok (.message sch)
  match f.label, base with
  | .plain, .scalar st => .ok (.scalar st)
  | .plain, .message s => .ok (.message s)
  | .plain, .external parts => .ok (.external parts)
  | .repeated, .scalar st =>
      if f.packed && !st.packable then
        .error s!"field '{f.name}': type is not packable, so [packed = true] is invalid"
      else .ok (.repeated (.scalar st))
  | .repeated, .message s =>
      if f.packed then
        .error s!"field '{f.name}': message fields cannot be packed"
      else .ok (.repeated (.message s))
  | .repeated, .external parts =>
      if f.packed then
        .error s!"field '{f.name}': message fields cannot be packed"
      else .ok (.repeated (.external parts))
  | .optional, .scalar st => .ok (.optional st)
  | .optional, .message _ =>
      .error s!"field '{f.name}': optional message fields are not supported"
  | .optional, .external _ =>
      .error s!"field '{f.name}': optional message fields are not supported"
end

private def parseDecls (src : String) : Except String (List Decl) := do
  let toks ← lexTokens src.toList
  let (decls, rest) ← parseTopLevel [] toks
  match rest with
  | [] => pure decls
  | ts => .error s!"unexpected trailing input near {describeNext ts}"

private def findRootMessage (decls : List Decl) (name : String) :
    Except String (List (List String × Decl) × List String × List FieldAst) := do
  let env := flattenDecls [] decls
  checkEnvUnique env
  let path := [name]
  match env.find? (fun e => e.1 == path) with
  | some (_, .message _ fields _) => .ok (env, path, fields)
  | some (_, .enum _ _) => .error s!"'{name}' is an enum, not a message"
  | none => .error s!"message '{name}' is not declared"

private def resolveRootMessage (decls : List Decl) (name : String) :
    Except String SchemaExpr := do
  let (env, path, fields) ← findRootMessage decls name
  resolveMessage env [] path fields

private def singleMessageName (decls : List Decl) : Except String String :=
  let msgs := decls.filterMap fun d =>
    match d with
    | .message n _ _ => some n
    | .enum _ _ => none
  match msgs with
  | [] => .error "no message declared in schema source"
  | [n] => .ok n
  | _ =>
      .error s!"multiple messages declared ({String.intercalate ", " msgs}); use parseMessage to choose one"

/-- Parse a proto3 schema source and resolve the top-level message `name` as an
unresolved schema expression.  Named types not declared in the source become
`.external` references. -/
def parseMessageExpr (src : String) (name : String) : Except String SchemaExpr := do
  let decls ← parseDecls src
  resolveRootMessage decls name

/-- Parse a proto3 schema source that declares exactly one top-level message as
an unresolved schema expression. -/
def parseSchemaExpr (src : String) : Except String SchemaExpr := do
  let decls ← parseDecls src
  let name ← singleMessageName decls
  resolveRootMessage decls name

mutual
private partial def exprToFieldTy : SchemaTy → Except String FieldTy
  | .scalar st => .ok (.scalar st)
  | .message fields => do
      let s ← exprToSchema fields
      .ok (.message s)
  | .repeated t => do
      let t' ← exprToElemTy t
      .ok (.repeated t')
  | .optional st => .ok (.optional st)
  | .external parts =>
      .error s!"unknown type '{String.intercalate "." parts}' (not declared in the schema source)"

private partial def exprToElemTy : SchemaTy → Except String ElemTy
  | .scalar st => .ok (.scalar st)
  | .message fields => do
      let s ← exprToSchema fields
      .ok (.message s)
  | .repeated _ => .error "nested repeated fields are not supported"
  | .optional _ => .error "optional fields cannot be elements of a repeated field"
  | .external parts =>
      .error s!"unknown type '{String.intercalate "." parts}' (not declared in the schema source)"

private partial def exprToSchema : SchemaExpr → Except String Schema
  | [] => .ok []
  | (n, t) :: rest => do
      let ty ← exprToFieldTy t
      let tail ← exprToSchema rest
      .ok ((n, ty) :: tail)
end

/-- Parse a proto3 schema source and resolve the top-level message `name` as the
root schema.  Message and enum declarations may contain nested declarations and
may reference types declared later in the file.  The source must be
self-contained; `parseSourceMessages` is the entry point used by `schema%` for
code generation, where undeclared names refer to Lean types with `Proto`
instances. -/
def parseMessage (src : String) (name : String) : Except String CanonicalSchema := do
  let decls ← parseDecls src
  let expr ← resolveRootMessage decls name
  let sch ← exprToSchema expr
  if h : Schema.wf sch = true then .ok ⟨sch, h⟩
  else .error s!"message '{name}' does not form a well-formed schema"

/-- Parse a proto3 schema source that declares exactly one top-level message,
and return its schema.  The source must be self-contained. -/
def parseSchema (src : String) : Except String CanonicalSchema := do
  let decls ← parseDecls src
  let name ← singleMessageName decls
  let expr ← resolveRootMessage decls name
  let sch ← exprToSchema expr
  if h : Schema.wf sch = true then .ok ⟨sch, h⟩
  else .error s!"message '{name}' does not form a well-formed schema"

/-! ### Parsed messages for code generation

`schema%` generates a Lean structure per message, so the generated structure
needs what the schema tree throws away: field **names** and the **names** of
the message types its fields reference (the schema inlines nested messages, a
structure references them). -/

/-- The type of a field as it appears in a generated Lean structure: declared
message and enum types are kept by declaration path. -/
inductive SourceTy where
  | scalar (st : ScalarTy)
  | enum (path : List String)
  | message (path : List String)
  | /-- A type name not declared in the source: resolved as a Lean type with a
  `Proto` instance. -/
    external (parts : List String)
  deriving Repr

/-- One field of a parsed message: its Lean-style name, field number, label
and type. -/
structure SourceField where
  name : String
  num : Nat
  repeated : Bool
  optional : Bool
  ty : SourceTy
  deriving Repr

/-- One message of a parsed proto3 source, with its declaration path (nested
messages are prefixed by their enclosing message, e.g. `["Outer", "Inner"]`). -/
structure SourceMessage where
  path : List String
  fields : List SourceField
  deriving Repr

private def resolveSourceField (env : List (List String × Decl)) (scope : List String)
    (f : FieldAst) : Except String SourceField := do
  let base : SourceTy ← match f.ty with
    | .scalar st => .ok (.scalar st)
    | .named parts =>
        match resolveType env scope parts with
        | none => .ok (.external parts)
        | some (target, .enum _ _) => .ok (.enum target)
        | some (target, .message _ _ _) => .ok (.message target)
  let packedOk (st : ScalarTy) : Except String Unit :=
    if f.packed && !st.packable then
      .error s!"field '{f.name}': type is not packable, so [packed = true] is invalid"
    else .ok ()
  let msgPackedOk : Except String Unit :=
    if f.packed then .error s!"field '{f.name}': message fields cannot be packed"
    else .ok ()
  let repeated := f.label == Label.repeated
  let optional := f.label == Label.optional
  match base with
  | .scalar st =>
      packedOk st
      .ok { name := f.name, num := f.num, repeated := repeated, optional := optional,
            ty := .scalar st }
  | .enum path =>
      if f.packed then
        -- enums are varints, hence packable
        .ok { name := f.name, num := f.num, repeated := repeated, optional := optional,
              ty := .enum path }
      else
        .ok { name := f.name, num := f.num, repeated := repeated, optional := optional,
              ty := .enum path }
  | .message path =>
      msgPackedOk
      if optional then
        .error s!"field '{f.name}': optional message fields are not supported"
      else
        .ok { name := f.name, num := f.num, repeated := repeated, optional := false,
              ty := .message path }
  | .external parts =>
      msgPackedOk
      if optional then
        .error s!"field '{f.name}': optional message fields are not supported"
      else
        .ok { name := f.name, num := f.num, repeated := repeated, optional := false,
              ty := .external parts }

private partial def sourceMessagesOf (env : List (List String × Decl)) :
    List (List String × Decl) → Except String (List SourceMessage)
  | [] => .ok []
  | (_, .enum _ _) :: rest => sourceMessagesOf env rest
  | (path, .message _ fields _) :: rest => do
      checkFields (String.intercalate "." path) fields
      let sfields ← (sortFields fields).mapM (resolveSourceField env path)
      let tail ← sourceMessagesOf env rest
      .ok ({ path := path, fields := sfields } :: tail)

private def depsOf (m : SourceMessage) : List (List String) :=
  m.fields.filterMap fun f =>
    match f.ty with
    | .message path => some path
    | _ => none

private partial def checkAcyclic (msgs : List SourceMessage) (path : List String)
    (visiting : List (List String)) : Except String Unit := do
  if visiting.contains path then
    .error s!"recursive message type '{String.intercalate "." path}' is not supported"
  match msgs.find? (fun m => m.path == path) with
  | none => .ok ()
  | some m => do
      for d in depsOf m do
        checkAcyclic msgs d (path :: visiting)

/-- Order messages so that every message comes after the messages its fields
reference (stable otherwise). -/
private def topoOrder (msgs : List SourceMessage) : List SourceMessage :=
  let rec loop (fuel : Nat) (done : List (List String)) (remaining : List SourceMessage)
      (acc : List SourceMessage) : List SourceMessage :=
    match fuel with
    | 0 => acc.reverse ++ remaining
    | fuel + 1 =>
        match remaining.find? (fun m => (depsOf m).all (fun d => done.contains d)) with
        | none => acc.reverse ++ remaining
        | some m =>
            loop fuel (m.path :: done)
              (remaining.filter (fun x => x.path != m.path))
              (m :: acc)
  loop msgs.length [] msgs []

/-- Parse a proto3 source into its messages with field names and named type
references kept: the input for generating Lean structures.  Messages are
returned in dependency order (dependencies first).  Recursive message types and
the other unsupported constructs are rejected. -/
def parseSourceMessages (src : String) : Except String (List SourceMessage) := do
  let decls ← parseDecls src
  let env := flattenDecls [] decls
  checkEnvUnique env
  let msgs ← sourceMessagesOf env env
  if msgs.isEmpty then
    .error "no message declared in schema source"
  else
    for m in msgs do
      checkAcyclic msgs m.path []
    .ok (topoOrder msgs)

end CanonicalProto
