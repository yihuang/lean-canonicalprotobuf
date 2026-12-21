/-
  Canonical Protobuf: executable tests.

  Each `#eval check` is evaluated by the compiler during `lake build`; a failing
  check aborts the build, so building the project doubles as a test suite for
  the encoder, the strict decoder, the canonicity predicate, the schema
  well-formedness proofs, and the construction API.

  This module is deliberately not imported by `CanonicalProtobuf`: importing the
  library should neither pollute the namespace with fixtures nor run `#eval`
  checks.  It is built as part of the `CanonicalProtobuf` library target (see
  `lakefile.toml`).
-/
import CanonicalProtobuf.Bijection
import CanonicalProtobuf.Equality
import CanonicalProtobuf.Build
import CanonicalProtobuf.SchemaMacro
import CanonicalProtobuf.Wire

namespace CanonicalProto

/-- Build-time assertion: throws (failing the build) when `b` is false. -/
private def check (name : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"ok: {name}"
  else throw (IO.userError s!"FAILED: {name}")

/- Round-trip check: decoding the canonical encoding recovers the value. -/
private def roundtrip (s : CanonicalSchema) (m : Msg) : Bool :=
  match decodeBodyCanon s (encodeMsg s m) with
  | some m' => msgBeq m m'
  | none => false

/- Strictness check: the decoder rejects `b` outright. -/
private def rejected (s : CanonicalSchema) (b : Bytes) : Bool := (decodeBodyCanon s b).isNone

/-! ### A schema and an example message

```proto
message Friend { string name = 1; int32 id = 2; }
message Person {
  string          name   = 1;
  int32           id     = 2;
  repeated uint32 scores = 3;   // packed
  string          email  = 4;
  Friend          friend = 5;
  repeated string tags   = 6;   // one occurrence per element
}
```
-/

def friendSchema : CanonicalSchema :=
  ⟨[(1, .scalar .string), (2, .scalar .int32)], by decide⟩

def personSchema : CanonicalSchema :=
  ⟨[(1, .scalar .string), (2, .scalar .int32), (3, .repeated (.scalar .uint32)),
    (4, .scalar .string), (5, .message friendSchema.fields), (6, .repeated (.scalar .string))],
   by decide⟩

def al : Bytes := bytes [0x41, 0x6C]      -- "Al"
def xs : Bytes := bytes [0x78]            -- "x"
def ys : Bytes := bytes [0x79]            -- "y"

def person1 : Msg :=
  [(1, .scalar (.s al)), (2, .scalar (.n 42)), (3, .repeated [.n 1, .n 300]),
   (6, .scalar (.s xs)), (6, .scalar (.s ys))]

def person1Bytes : Bytes := bytes [0x0a, 0x02, 0x41, 0x6c, 0x10, 0x2a,
  0x1a, 0x03, 0x01, 0xac, 0x02, 0x32, 0x01, 0x78, 0x32, 0x01, 0x79]

#eval check "person encodes to the expected bytes"
  (encodeMsg personSchema person1 == person1Bytes)
#eval check "person is canonical" (canonMsg personSchema person1)
#eval check "person round-trips" (roundtrip personSchema person1)

/-! ### Nested messages -/

def nested : Msg := [(5, .message [(1, .scalar (.s al))])]
#eval check "nested message round-trips" (roundtrip personSchema nested)
#eval check "empty nested message round-trips"
  (roundtrip personSchema [(5, .message [])])

/-! ### Defaults and explicit presence -/

def optInt32 : CanonicalSchema := ⟨[(1, .optional .int32)], by decide⟩
#eval check "default scalar is not canonical"
  (!(canonMsg personSchema [(2, .scalar (.n 0))]))
#eval check "optional zero encodes its presence"
  (encodeMsg optInt32 [(1, .scalar (.n 0))] == bytes [0x08, 0x00])
#eval check "optional zero is canonical" (canonMsg optInt32 [(1, .scalar (.n 0))])

/-! ### Strict rejection

Over-long varint, wrong field order, unknown field, unpacked run, truncated
payload, and a nested message with a default scalar written out. -/

#eval check "over-long varint is rejected"
  (rejected personSchema (bytes [0x10, 0x80, 0x00]))
#eval check "wrong field order is rejected"
  (rejected personSchema (bytes [0x10, 0x01, 0x08, 0x41]))
#eval check "unknown field is rejected"
  (rejected personSchema (bytes [0x78, 0x01]))
#eval check "unpacked run is rejected"
  (rejected personSchema (bytes [0x18, 0x01]))
#eval check "truncated payload is rejected"
  (rejected personSchema (bytes [0x0a, 0x02, 0x41]))
#eval check "non-canonical nested message is rejected"
  (rejected friendSchema (bytes [0x0a, 0x01, 0x41, 0x10, 0x00]))

/-! ### Integer encodings -/

def int32Schema : CanonicalSchema := ⟨[(1, .scalar .int32)], by decide⟩
def sint32Schema : CanonicalSchema := ⟨[(1, .scalar .sint32)], by decide⟩
def fixed32Schema : CanonicalSchema := ⟨[(1, .scalar .fixed32)], by decide⟩
def boolSchema : CanonicalSchema := ⟨[(1, .scalar .bool)], by decide⟩
def uint32Schema : CanonicalSchema := ⟨[(1, .scalar .uint32)], by decide⟩
def stringSchema : CanonicalSchema := ⟨[(1, .scalar .string)], by decide⟩

def minInt32 : Msg := [(1, .scalar (.n (2 ^ 64 - 1)))]   -- -2147483648, sign-extended
def minInt32Bytes : Bytes := bytes [0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0x01]

#eval check "min int32 is a ten-byte sign-extended varint"
  (encodeMsg int32Schema minInt32 == minInt32Bytes)
#eval check "min int32 round-trips" (roundtrip int32Schema minInt32)

#eval check "sint32 zigzags -1 to 1"
  (encodeMsg sint32Schema [(1, .scalar (.n 1))] == bytes [0x08, 0x01])
#eval check "sint32 zigzags -150 to 300"
  (encodeMsg sint32Schema [(1, .scalar (.n 300))] == bytes [0x08, 0xac, 0x02])

#eval check "fixed32 is little-endian"
  (encodeMsg fixed32Schema [(1, .scalar (.n 0x01020304))]
    == bytes [0x0d, 0x04, 0x03, 0x02, 0x01])

/-! ### Range and UTF-8 checks -/

#eval check "bool 1 is canonical" (canonMsg boolSchema [(1, .scalar (.n 1))])
#eval check "bool 2 is not canonical"
  (!(canonMsg boolSchema [(1, .scalar (.n 2))]))

def bigUint32 : Msg := [(1, .scalar (.n (2 ^ 32)))]
#eval check "uint32 above 2^32 is not canonical"
  (!(canonMsg uint32Schema bigUint32))
#eval check "uint32 above 2^32 is rejected on the wire"
  (rejected uint32Schema (bytes [0x08, 0x80, 0x80, 0x80, 0x80, 0x10]))

#eval check "invalid UTF-8 is not canonical"
  (!(canonMsg stringSchema [(1, .scalar (.s (bytes [0xff])))]))
#eval check "valid UTF-8 is canonical"
  (canonMsg stringSchema [(1, .scalar (.s al))])

/-! ### Repeated fields -/

def tagSchema : CanonicalSchema := ⟨[(1, .repeated (.scalar .string))], by decide⟩
#eval check "empty repeated element is accepted"
  ((decodeBodyCanon tagSchema (bytes [0x0a, 0x00])).isSome)
#eval check "repeated string is canonical"
  (canonMsg tagSchema [(1, .scalar (.s al))])

/-! ### Schema source syntax -/

def personSource : CanonicalSchema := schema% Person "
  message Friend { string name = 1; int32 id = 2; }
  message Person {
    string          name   = 1;
    int32           id     = 2;
    repeated uint32 scores = 3;
    string          email  = 4;
    Friend          friend = 5;
    repeated string tags   = 6;
  }
"

#eval check "schema source: multi-message root selection"
  (personSource.fields == personSchema.fields)
#eval check "schema source: parsed schema encodes person"
  (encodeMsg personSource person1 == person1Bytes)
#eval check "schema source: single message with optional"
  ((schema% "message M { optional int32 age = 1; }").fields == optInt32.fields)
#eval check "schema source: fields are sorted by number"
  ((schema% "message M { int32 b = 2; string a = 1; }").fields ==
    [(1, .scalar .string), (2, .scalar .int32)])
#eval check "schema source: nested message declaration"
  ((schema% "
     message Outer {
       message Inner { string s = 1; }
       Inner inner = 1;
     }
   ").fields == [(1, .message ([(1, .scalar .string)] : Schema))])
#eval check "schema source: enum is an int32-range varint scalar"
  ((schema% "
     enum Color { NONE = 0; RED = 1; }
     message M { Color color = 1; }
   ").fields == [(1, .scalar .enum)])
#eval check "schema source: repeated scalar is one packed entry"
  ((schema% "message M { repeated uint32 xs = 1; }").fields ==
    [(1, .repeated (.scalar .uint32))])
#eval check "schema source: comments and package/syntax are accepted"
  ((schema% "
     // line comment
     syntax = \"proto3\";
     package demo.deep;
     /* block
        comment */
     message M { string s = 1; reserved 2, 3 to 5; }
   ").fields == [(1, .scalar .string)])

def peopleFromSource : CanonicalSchema := schema% "
  message People {
    repeated personSchema people = 1;
  }
"

#eval check "schema source: external CanonicalSchema as a field type"
  (peopleFromSource.fields == [(1, .repeated (.message personSchema.fields))])
#eval check "schema source: external schema inside a nested declaration"
  ((schema% "
     message Outer {
       message Inner { friendSchema friend = 1; }
       repeated Inner items = 1;
     }
   ").fields == [(1, .repeated (.message [(1, .message friendSchema.fields)]))])

def wrapSchema (s : CanonicalSchema) : CanonicalSchema := schema% "
  message Wrapper { s payload = 1; }
"

#eval check "schema source: local CanonicalSchema parameter is resolved"
  ((wrapSchema friendSchema).fields == [(1, .message friendSchema.fields)])
#eval check "schema source: external schema round-trips through the encoder"
  (roundtrip peopleFromSource [(1, .message [(1, .scalar (.s al)), (2, .scalar (.n 42))])])

private def parseError? (src : String) : Option String :=
  match parseSchema src with
  | .error e => some e
  | .ok _ => none

#eval check "schema source: recursive message is rejected"
  ((parseError? "message A { A next = 1; }").isSome)
#eval check "schema source: unknown field type is rejected"
  ((parseError? "message A { Missing x = 1; }").isSome)
#eval check "schema source: duplicate field number is rejected"
  ((parseError? "message A { int32 x = 1; int32 y = 1; }").isSome)
#eval check "schema source: packed=false is rejected"
  ((parseError? "message A { repeated int32 xs = 1 [packed = false]; }").isSome)
#eval check "schema source: map fields are rejected"
  ((parseError? "message A { map<string, int32> m = 1; }").isSome)
#eval check "schema source: proto2 is rejected"
  ((parseError? "syntax = \"proto2\"; message A { optional int32 x = 1; }").isSome)
#eval check "schema source: multiple messages require parseMessage"
  ((parseError? "message A { int32 x = 1; } message B { int32 y = 1; }").isSome)


/-! ### Correct-by-construction building (`Build.lean`)

`build` turns data into a `CanonicalMsg` with no proof obligation: the `Struct`
is indexed by the schema, the `Slot` smart constructors take host values
(`String`, `Int32`, `UInt32`, `Bool`, ...), and proto3 defaults become absence
by construction. -/

def person1Built : Struct personSchema.fields :=
  .cons (.string "Al")
  (.cons (.int32 42)
  (.cons (.repUint32 [1, 300])
  (.cons .absent
  (.cons .absentMsg
  (.cons (.repString ["x", "y"])
   .nil)))))

#eval check "builder: assembled message is the hand-written one"
  (Struct.toMsg person1Built == person1)
#eval check "builder: encoding matches the expected bytes"
  (encode personSchema (build personSchema person1Built) == person1Bytes)
#eval check "builder: built message round-trips"
  (((decode personSchema (encode personSchema (build personSchema person1Built)))).map CanonMsg.val
    == some person1)

def friendBuilt : CanonMsg friendSchema.fields :=
  build friendSchema (.cons (.string "Bo") (.cons (.int32 7) .nil))

def bobBuilt : CanonicalMsg personSchema :=
  build personSchema (.cons (.string "Bob") (.cons .absent (.cons (.repUint32 [])
    (.cons .absent (.cons (.msg friendBuilt) (.cons (.repString []) .nil))))))

#eval check "builder: nested message encodes"
  (encode personSchema bobBuilt ==
    bytes [0x0a, 0x03, 0x42, 0x6f, 0x62, 0x2a, 0x06, 0x0a, 0x02, 0x42, 0x6f, 0x10, 0x07])

#eval check "builder: uint32 default is omitted"
  (Struct.toMsg (.cons (.uint32 0) .nil : Struct [(1, .scalar .uint32)]) == [])
#eval check "builder: bool default is omitted"
  (Struct.toMsg (.cons (.bool false) .nil : Struct [(1, .scalar .bool)]) == [])
#eval check "builder: empty string is omitted"
  (Struct.toMsg (.cons (.string "") .nil : Struct [(1, .scalar .string)]) == [])
#eval check "builder: non-ASCII string is UTF-8"
  (encodeMsg stringSchema
      (Struct.toMsg (.cons (.string "中") .nil : Struct [(1, .scalar .string)]))
    == bytes [0x0a, 0x03, 0xe4, 0xb8, 0xad])
#eval check "builder: optional zero is still present"
  (encodeMsg optInt32
      (Struct.toMsg (.cons (.opt (0 : Int32)) .nil : Struct [(1, .optional .int32)]))
    == bytes [0x08, 0x00])
#eval check "builder: int32 -1 sign-extends to the ten-byte varint"
  (encodeMsg int32Schema
      (Struct.toMsg (.cons (.int32 (-1)) .nil : Struct [(1, .scalar .int32)]))
    == minInt32Bytes)
#eval check "builder: sint32 zigzags -1 to 1"
  (encodeMsg sint32Schema
      (Struct.toMsg (.cons (.sint32 (-1)) .nil : Struct [(1, .scalar .sint32)]))
    == bytes [0x08, 0x01])
#eval check "builder: sint32 zigzags 150 to 300"
  (encodeMsg sint32Schema
      (Struct.toMsg (.cons (.sint32 150) .nil : Struct [(1, .scalar .sint32)]))
    == bytes [0x08, 0xac, 0x02])

end CanonicalProto
