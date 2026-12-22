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
import CanonicalProtobuf.Proto
import CanonicalProtobuf.ProtoMsg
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

/-! ### Schema source syntax (`schema%`)

`schema% "..."` declares, for every message in the source, a Lean structure
with the proto field names, host-typed fields and proto3 default values, plus
`Name.schema` and the `Proto` instance. -/

schema% "
  message Friend { string name = 1; int32 id = 2; }
  message Person {
    string          name   = 1;
    int32           id     = 2;
    repeated uint32 scores = 3;
    optional string email  = 4;
    Friend          friend = 5;
    repeated string tags   = 6;
  }
"

#eval check "schema%: generated schema matches the hand-written schema"
  (Person.schema.fields ==
    [(1, .scalar .string), (2, .scalar .int32), (3, .repeated (.scalar .uint32)),
     (4, .optional .string), (5, .message friendSchema.fields),
     (6, .repeated (.scalar .string))])
#eval check "schema%: generated schema encodes the hand-written message"
  (encodeMsg Person.schema person1 == person1Bytes)
#eval check "schema%: generated structure encodes to the same bytes"
  (Proto.toBytes (α := Person)
     { name := "Al", id := 42, scores := [1, 300], tags := ["x", "y"] }
    == person1Bytes)
#eval check "schema%: generated structure has proto3 defaults"
  (({} : Person).name == "" && ({} : Person).id == 0 && ({} : Person).scores == [] &&
   ({} : Person).email == none && ({} : Person).friend.isNone && ({} : Person).tags == [])

schema% "message OptMsg { optional int32 age = 1; }"
#eval check "schema%: optional scalar becomes Option; None is absent, some 0 is present"
  (OptMsg.schema.fields == optInt32.fields &&
   Proto.toBytes (α := OptMsg) { age := some 0 } == bytes [0x08, 0x00] &&
   Proto.toBytes (α := OptMsg) {} == bytes [])

schema% "message SortedMsg { int32 b = 2; string a = 1; }"
#eval check "schema%: fields are sorted by number"
  (SortedMsg.schema.fields == [(1, .scalar .string), (2, .scalar .int32)] &&
   Proto.toBytes (α := SortedMsg) { a := "x", b := 1 }
     == bytes [0x0a, 0x01, 0x78, 0x10, 0x01])

schema% "
  message Outer {
    message Inner { string s = 1; }
    Inner inner = 1;
  }
"
#eval check "schema%: nested message becomes a nested structure"
  (Outer.schema.fields == [(1, .message ([(1, .scalar .string)] : Schema))] &&
   Outer.Inner.schema.fields == [(1, .scalar .string)] &&
   Proto.toBytes (α := Outer) { inner := some { s := "x" } }
     == bytes [0x0a, 0x03, 0x0a, 0x01, 0x78])

schema% "
  enum Color { NONE = 0; RED = 1; }
  message EnumMsg { Color color = 1; }
"
#eval check "schema%: enum is an int32-range varint scalar"
  (EnumMsg.schema.fields == [(1, .scalar .enum)] &&
   Proto.toBytes (α := EnumMsg) { color := 1 } == bytes [0x08, 0x01])

schema% "message RepMsg { repeated uint32 xs = 1; }"
#eval check "schema%: repeated scalar is one packed entry"
  (RepMsg.schema.fields == [(1, .repeated (.scalar .uint32))] &&
   Proto.toBytes (α := RepMsg) { xs := [1, 300] } == bytes [0x0a, 0x03, 0x01, 0xac, 0x02])

schema% "
  // line comment
  syntax = \"proto3\";
  package demo.deep;
  /* block
     comment */
  message CmtMsg { string s = 1; reserved 2, 3 to 5; }
"
#eval check "schema%: comments and package/syntax are accepted"
  (CmtMsg.schema.fields == [(1, .scalar .string)])

schema% "
  message HolderMsg { ItemMsg item = 1; }
  message ItemMsg { string s = 1; }
"
#eval check "schema%: forward references are declared in dependency order"
  (HolderMsg.schema.fields == [(1, .message [(1, .scalar .string)])] &&
   Proto.toBytes (α := HolderMsg) { item := some { s := "x" } }
     == bytes [0x0a, 0x03, 0x0a, 0x01, 0x78])

schema% "message People { repeated Friend people = 1; }"
#eval check "schema%: external Lean type with a Proto instance as a field type"
  (People.schema.fields == [(1, .repeated (.message Friend.schema.fields))])
#eval check "schema%: main structure round-trips through the generated codec"
  (match Proto.ofBytes (α := Person)
      (Proto.toBytes (α := Person)
        { name := "Bob", friend := some { name := "Bo", id := 7 }, tags := ["t"] }) with
   | some v => v.name == "Bob" && v.friend.map (fun f => f.name == "Bo") == some true &&
       v.tags == ["t"]
   | none => false)
#eval check "schema%: external-type structure round-trips"
  (match Proto.ofBytes (α := People)
      (Proto.toBytes (α := People) { people := [{ name := "Al", id := 42 }] }) with
   | some v => match v.people with
     | [p] => p.name == "Al" && p.id == 42
     | _ => false
   | none => false)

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
#eval check "parseSchema: multiple messages require parseMessage"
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

/-! ### `proto_msg`: hand-written structures with protobuf metadata

The structure is an ordinary Lean declaration; `proto_msg` supplies field numbers
and (where the host type is ambiguous) the proto scalar type. -/

structure FriendRec where
  name : String := ""
  id   : Int32  := 0
  deriving Inhabited

proto_msg FriendRec where
  name = 1
  id   = 2

structure PersonRec where
  name   : String           := ""
  id     : Int32            := 0
  scores : List UInt32      := []
  email  : Option String    := none
  friend : Option FriendRec := none

proto_msg PersonRec where
  name   = 1
  id     = 2
  scores = 3
  email  = 4
  friend = 5

/-- The schema `proto_msg PersonRec` is expected to produce. -/
private def personRecSchema : Schema :=
  [(1, .scalar .string), (2, .scalar .int32), (3, .repeated (.scalar .uint32)),
   (4, .optional .string), (5, .message friendSchema.fields)]

def aliceRec : PersonRec :=
  { name := "Al", id := 42, scores := [1, 300], email := none, friend := none }

#eval check "proto_msg: generated schema matches the expected schema"
  (PersonRec.schema.fields == personRecSchema)
#eval check "proto_msg: schema equals the hand-written schema (same codec)"
  (encode PersonRec.schema (build PersonRec.schema (PersonRec.instProto.toStruct aliceRec)) ==
    Proto.toBytes aliceRec)
#eval check "proto_msg: record encodes to the expected bytes"
  (Proto.toBytes aliceRec ==
    bytes [0x0a, 0x02, 0x41, 0x6c, 0x10, 0x2a, 0x1a, 0x03, 0x01, 0xac, 0x02])

def bobRec : PersonRec :=
  { name := "Bob", email := some "", friend := some { name := "Bo", id := 7 } }

#eval check "proto_msg: nested message and optional presence encode"
  (Proto.toBytes bobRec ==
    bytes [0x0a, 0x03, 0x42, 0x6f, 0x62, 0x22, 0x00, 0x2a, 0x06, 0x0a, 0x02, 0x42, 0x6f, 0x10, 0x07])

private def checkAlice (o : Option PersonRec) : Bool :=
  match o with
  | none => false
  | some v =>
      v.name == "Al" && v.id == 42 && v.scores == [1, 300] &&
      v.email == none && v.friend.isNone

private def checkBob (o : Option PersonRec) : Bool :=
  match o with
  | none => false
  | some v =>
      v.name == "Bob" && v.id == 0 && v.scores == [] && v.email == some "" &&
      match v.friend with
      | some f => f.name == "Bo" && f.id == 7
      | none => false

#eval check "proto_msg: record round-trips"
  (checkAlice (Proto.ofBytes (α := PersonRec) (Proto.toBytes aliceRec)))
#eval check "proto_msg: optional empty string keeps its presence; message defaults decode"
  (checkBob (Proto.ofBytes (α := PersonRec) (Proto.toBytes bobRec)))
#eval check "proto_msg: default record encodes to the empty message"
  (Proto.toBytes (α := PersonRec) {} == bytes [] && (Proto.toBytes (α := FriendRec) {}).isEmpty)
#eval check "proto_msg: strict decoding rejects non-canonical bytes"
  ((Proto.ofBytes (α := PersonRec) (bytes [0x10, 0x80, 0x00])).isNone)

/-! A bare (non-`Option`) message field: encoded as always present, decoded
from an absent field as its default value. -/

structure BarePerson where
  name   : String    := ""
  friend : FriendRec := {}

proto_msg BarePerson where
  name   = 1
  friend = 2

#eval check "proto_msg: bare message field schema"
  (BarePerson.schema.fields == [(1, .scalar .string), (2, .message friendSchema.fields)])
#eval check "proto_msg: bare message field is always written, even when default"
  (Proto.toBytes (α := BarePerson) {} == bytes [0x12, 0x00] &&
   Proto.toBytes (α := BarePerson) { name := "a" }
     == bytes [0x0a, 0x01, 0x61, 0x12, 0x00])

private def checkBare (o : Option BarePerson) (name fname : String) : Bool :=
  match o with
  | none => false
  | some v => v.name == name && v.friend.name == fname && v.friend.id == 0

#eval check "proto_msg: absent bare message field decodes to the default value"
  (checkBare (Proto.ofBytes (α := BarePerson) (bytes [0x0a, 0x01, 0x61])) "a" "" &&
   checkBare (Proto.ofBytes (α := BarePerson) (bytes [0x12, 0x03, 0x0a, 0x01, 0x62])) "" "b")
#eval check "proto_msg: bare message field round-trips"
  (checkBare (Proto.ofBytes (α := BarePerson)
      (Proto.toBytes (α := BarePerson) { name := "a" })) "a" "" &&
   checkBare (Proto.ofBytes (α := BarePerson)
      (Proto.toBytes (α := BarePerson) { friend := { name := "b" } })) "" "b")

structure ShuffledRec where
  second : UInt32 := 0
  first  : String := ""

proto_msg ShuffledRec where
  second = 2
  first  = 1

#eval check "proto_msg: declaration order need not match field numbers"
  (ShuffledRec.schema.fields == [(1, .scalar .string), (2, .scalar .uint32)])
#eval check "proto_msg: fields are emitted in number order"
  (Proto.toBytes (α := ShuffledRec) { second := 5, first := "a" }
    == bytes [0x0a, 0x01, 0x61, 0x10, 0x05])

structure ScalarRec where
  z   : Int32 := 0
  b   : Bool  := false
  raw : Bytes := ByteArray.empty
  n   : Nat   := 0

proto_msg ScalarRec where
  z   = 1 as sint32
  b   = 2
  raw = 3
  n   = 4

#eval check "proto_msg: `as` overrides the default scalar type"
  (ScalarRec.schema.fields ==
    [(1, .scalar .sint32), (2, .scalar .bool), (3, .scalar .bytes), (4, .scalar .uvarint)])
#eval check "proto_msg: sint32 override zigzags and round-trips"
  (Proto.toBytes (α := ScalarRec) { z := -1, b := true, raw := bytes [0xde], n := 300 }
      == bytes [0x08, 0x01, 0x10, 0x01, 0x1a, 0x01, 0xde, 0x20, 0xac, 0x02] &&
    match Proto.ofBytes (α := ScalarRec)
        (Proto.toBytes (α := ScalarRec) { z := -150, b := true, raw := bytes [0xde], n := 300 }) with
    | some v => v.z.toInt == -150 && v.b && v.raw.toList == [0xde] && v.n == 300
    | none => false)

structure TagRec where
  k : String := ""

proto_msg TagRec where
  k = 1

structure DocRec where
  tags  : List String := []
  items : List TagRec := []
  opt   : Option Int32 := none

proto_msg DocRec where
  tags  = 1
  items = 2
  opt   = 3

private def showDocRec : Option DocRec → String
  | none => "none"
  | some v => s!"{v.tags}/{v.items.map (fun t => t.k)}/{v.opt.map (·.toInt)}"

#eval check "proto_msg: repeated strings and messages round-trip"
  (showDocRec (Proto.ofBytes (α := DocRec)
      (Proto.toBytes (α := DocRec)
        { tags := ["x", "y"], items := [{ k := "a" }, { k := "b" }], opt := some 0 }))
    == "[x, y]/[a, b]/(some 0)")

/-! ### oneof -/

schema% "
  message OneofSub { string s = 1; }
  message OneofMsg {
    string name = 1;
    oneof contact {
      string email = 2;
      int32  phone = 3;
      OneofSub sub = 4;
    }
    uint32 age = 5;
  }
"

#eval check "schema%: oneof generates grouped schema fields"
  (OneofMsg.schema.fields ==
    [(1, .scalar .string),
     (2, .oneof 0 (.scalar .string)),
     (3, .oneof 0 (.scalar .int32)),
     (4, .oneof 0 (.message [(1, .scalar .string)])),
     (5, .scalar .uint32)])

private def showOneofMsg : Option OneofMsg → String
  | none => "none"
  | some v =>
      let contact := match v.contact with
        | none => "none"
        | some (.email e) => s!"email:{e}"
        | some (.phone p) => s!"phone:{p.toInt}"
        | some (.sub s) => s!"sub:{s.s}"
      s!"{v.name}/{contact}/{v.age.toNat}"

#eval check "schema%: oneof absent is the empty message"
  (Proto.toBytes (α := OneofMsg) {} == bytes [] &&
   showOneofMsg (Proto.ofBytes (α := OneofMsg) (bytes [])) == "/none/0")
#eval check "schema%: selected oneof scalar default is encoded"
  (Proto.toBytes (α := OneofMsg) { contact := some (.email "") } == bytes [0x12, 0x00] &&
   showOneofMsg (Proto.ofBytes (α := OneofMsg) (bytes [0x12, 0x00])) == "/email:/0")
#eval check "schema%: selected oneof message may be empty and is encoded"
  (Proto.toBytes (α := OneofMsg) { contact := some (.sub { s := "" }) } == bytes [0x22, 0x00] &&
   showOneofMsg (Proto.ofBytes (α := OneofMsg) (bytes [0x22, 0x00])) == "/sub:/0")
#eval check "schema%: oneof round-trips with other fields"
  (showOneofMsg (Proto.ofBytes (α := OneofMsg)
      (Proto.toBytes (α := OneofMsg)
        { name := "Al", contact := some (.phone 0), age := 7 }))
    == "Al/phone:0/7")
#eval check "schema%: two members of one oneof are rejected"
  ((Proto.ofBytes (α := OneofMsg) (bytes [0x12, 0x00, 0x18, 0x00])).isNone)
#eval check "schema%: repeated occurrence of one oneof member is rejected"
  ((Proto.ofBytes (α := OneofMsg) (bytes [0x12, 0x00, 0x12, 0x00])).isNone)

private def parseOk? (src : String) : Option CanonicalSchema :=
  match parseSchema src with
  | .ok s => some s
  | .error _ => none

#eval check "schema source: oneof parses to grouped fields"
  ((parseOk? "message M { string a = 1; oneof g { string b = 2; int32 c = 3; } uint32 d = 4; }").map
      (fun s => s.fields ==
        [(1, .scalar .string), (2, .oneof 0 (.scalar .string)),
         (3, .oneof 0 (.scalar .int32)), (4, .scalar .uint32)])
    == some true)
#eval check "schema source: oneof conflict is non-canonical and rejected"
  (match parseOk? "message M { oneof g { string b = 2; int32 c = 3; } }" with
   | some s =>
       !canonMsg s [(2, .scalar (.s ByteArray.empty)), (3, .scalar (.n 0))] &&
       (decode s (bytes [0x12, 0x00, 0x18, 0x00])).isNone &&
       (decode s (bytes [0x12, 0x00])).isSome
   | none => false)
#eval check "schema source: repeated/optional inside oneof are rejected"
  ((parseError? "message M { oneof g { repeated int32 xs = 1; } }").isSome &&
   (parseError? "message M { oneof g { optional int32 x = 1; } }").isSome)
#eval check "schema source: empty oneof is rejected"
  ((parseError? "message M { oneof g { } }").isSome)
#eval check "schema source: duplicate oneof name is rejected"
  ((parseError? "message M { oneof g { int32 a = 1; } oneof g { int32 b = 2; } }").isSome)
#eval check "schema source: oneof name colliding with field is rejected"
  ((parseError? "message M { int32 g = 1; oneof g { int32 a = 2; } }").isSome)
#eval check "schema source: duplicate number across field and oneof is rejected"
  ((parseError? "message M { int32 a = 1; oneof g { int32 b = 1; } }").isSome)
#eval check "schema source: recursive message through oneof is rejected"
  ((parseError? "message M { oneof g { M next = 1; } }").isSome)

inductive OneofContact where
  | email (v : String)
  | phone (v : Int32)
  | enabled (v : Bool)
  deriving Repr, Inhabited

structure OptOneofRec where
  name : String := ""
  contact : Option OneofContact := none
  deriving Repr, Inhabited

proto_msg OptOneofRec where
  name = 1
  contact = oneof {
    email = 2
    phone = 3 as sint32
    enabled = 4
  }

private def showOptOneof : Option OptOneofRec → String
  | none => "none"
  | some v =>
      let c := match v.contact with
        | none => "none"
        | some (.email e) => s!"email:{e}"
        | some (.phone p) => s!"phone:{p.toInt}"
        | some (.enabled b) => s!"enabled:{b}"
      s!"{v.name}/{c}"

#eval check "proto_msg: optional oneof schema"
  (OptOneofRec.schema.fields ==
    [(1, .scalar .string), (2, .oneof 0 (.scalar .string)),
     (3, .oneof 0 (.scalar .sint32)), (4, .oneof 0 (.scalar .bool))])
#eval check "proto_msg: optional oneof absent and default are distinct"
  (Proto.toBytes (α := OptOneofRec) {} == bytes [] &&
   Proto.toBytes (α := OptOneofRec) { contact := some (.enabled false) } == bytes [0x20, 0x00] &&
   showOptOneof (Proto.ofBytes (α := OptOneofRec) (bytes [])) == "/none" &&
   showOptOneof (Proto.ofBytes (α := OptOneofRec) (bytes [0x20, 0x00])) == "/enabled:false")
#eval check "proto_msg: optional oneof round-trips"
  (showOptOneof (Proto.ofBytes (α := OptOneofRec)
      (Proto.toBytes (α := OptOneofRec) { name := "x", contact := some (.phone (-150)) }))
    == "x/phone:-150")
#eval check "proto_msg: optional oneof rejects two members"
  ((Proto.ofBytes (α := OptOneofRec) (bytes [0x12, 0x00, 0x20, 0x00])).isNone)

structure ReqOneofRec where
  contact : OneofContact := .email ""
  deriving Repr, Inhabited

proto_msg ReqOneofRec where
  contact = oneof {
    email = 2
    phone = 3
    enabled = 4
  }

private def showReqOneof : Option ReqOneofRec → String
  | none => "none"
  | some v => match v.contact with
    | .email e => s!"email:{e}"
    | .phone p => s!"phone:{p.toInt}"
    | .enabled b => s!"enabled:{b}"

#eval check "proto_msg: required oneof always writes one member"
  (Proto.toBytes (α := ReqOneofRec) { contact := .phone 0 } == bytes [0x18, 0x00] &&
   Proto.toBytes (α := ReqOneofRec) { contact := .email "" } == bytes [0x12, 0x00])
#eval check "proto_msg: required oneof round-trips"
  (showReqOneof (Proto.ofBytes (α := ReqOneofRec)
      (Proto.toBytes (α := ReqOneofRec) { contact := .enabled true })) == "enabled:true")
#eval check "proto_msg: required oneof rejects absent group strictly"
  ((Proto.ofBytes (α := ReqOneofRec) (bytes [])).isNone &&
   (Proto.ofBytes (α := ReqOneofRec) (bytes [0x0a, 0x00])).isNone)

end CanonicalProto
