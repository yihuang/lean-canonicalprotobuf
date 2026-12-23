# Canonical Protobuf in Lean 4

A **canonical** subset of Protocol Buffers 3 — one value, one byte string — with an
executable encoder, a decoder that accepts *only* canonical bytes, and a
machine-checked proof that the two are mutually inverse.

```lean
theorem bijection (s : CanonicalSchema) :
    (∀ m : CanonicalMsg s, decode s (encode s m) = some m) ∧          -- round trip
    (∀ (b : Bytes) (m : CanonicalMsg s), decode s b = some m → encode s m = b) ∧
    (∀ m₁ m₂ : CanonicalMsg s, encode s m₁ = encode s m₂ → m₁ = m₂)   -- injective
```

Status: **every theorem is proved, no `sorry`**, no dependencies beyond Lean core
(≈8.7k lines). The only axioms are `propext`, `Quot.sound` and `Classical.choice`.

```
CanonicalProtobuf/
  Wire.lean        minimal varints, little-endian fixed integers, length prefixes;
                   `Bytes = ByteArray` with an internal list view `ByteList`
  Model.lean       schemas, values, the canonicity predicate `canonMsg`,
                   `CanonicalMsg`
  Equality.lean    structural equality on values/types/schemas (`BEq`, `DecidableEq`)
  Encode.lean      the canonical encoder
  Decode.lean      the strict decoder
  PayloadProofs.lean  payload codecs: soundness and completeness lemmas
  DecoderProofs.lean  decoder soundness and completeness
  Bijection.lean   `encode`/`decode` on canonical messages; the bijection
  Fast.lean        `@[csimp]` ByteArray-backed encoder/decoder, proved equal
                   to the list-based model; compiled code uses this path
  Build.lean       correct-by-construction message builder (`Struct`, `Slot`, `build`)
  SchemaSource.lean  proto3 schema source parser (`parseSchema`, `parseMessage`)
  SchemaMacro.lean   the `schema%` command: proto3 source -> structure + schema + `Proto`
  Proto.lean        the `Proto` class: `toBytes`/`ofBytes` on user message types
  ProtoMsg.lean     the `proto_msg` command: protobuf metadata for a Lean structure
  Tests.lean       100 build-time checks (round trips, rejections, parsing, building)
```

## Why canonical, not merely deterministic

Proto3 has a "deterministic" serialisation mode, but it is not *canonical*: map
ordering is left to the implementation, `NaN` payloads and `-0.0` survive, and
unknown fields are preserved, so two conforming encoders can produce different
bytes for the same value. That is fine for caching heuristics and fatal for
anything that hashes, signs, or content-addresses wire bytes.

The fix used here is to carve out a subset of the format where the encoding is a
genuine bijection, and to make the decoder *reject* everything outside it —
over-long varints, unpacked repeated runs, unknown fields, wrong field order,
duplicate singular fields, non-minimal nesting. "Deterministic" then becomes a
theorem rather than a promise, and a canonicalisation function is unnecessary:
invalid inputs have no canonical form at all.

The design was derived from first principles;
[regen-network/canonical-proto3] (the "CER" rules) was used as a sanity check.

[regen-network/canonical-proto3]: https://github.com/regen-network/canonical-proto3

## Quick start

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned by
`lean-toolchain`.

```sh
lake build     # compiles the proofs and runs the build-time checks
```

```lean
import CanonicalProtobuf

open CanonicalProto

/-- `message User { string name = 1; int32 id = 2; repeated uint32 scores = 3; }` -/
def userSchema : CanonicalSchema :=
  ⟨[(1, .scalar .string), (2, .scalar .int32), (3, .repeated (.scalar .uint32))], by decide⟩

def alice : Msg :=
  [(1, .scalar (.s (bytes [0x61, 0x6C]))),  -- name = "al"
   (2, .scalar (.n 7)),                     -- id = 7
   (3, .repeated [.n 1, .n 300])]           -- scores = [1, 300]

#eval encodeMsg userSchema alice                                -- [10, 2, 97, 108, 16, 7, 26, 3, 1, 172, 2]
#eval canonMsg userSchema alice                                 -- true
#eval (decode userSchema (encodeMsg userSchema alice)).isSome    -- true
#eval (decode userSchema (bytes [0x10, 0x80, 0x00])).isNone      -- true: over-long varint
```

(`bytes : List Nat → Bytes` is a convenience from `Wire.lean`; `Bytes` is
Lean's `ByteArray`.)

The same schema can be written directly in proto3 source syntax; `schema%`
declares a Lean structure per message together with its `CanonicalSchema` and
its `Proto` instance:

```lean
schema% "
  message User {
    string          name   = 1;
    int32           id     = 2;
    repeated uint32 scores = 3;
  }
"
-- declares `structure User`, `User.schema : CanonicalSchema`, `Proto User`

#eval Proto.toBytes (α := User) { name := "al", id := 7, scores := [1, 300] }
#eval (Proto.ofBytes (α := User) (Proto.toBytes (α := User) { name := "al", id := 7, scores := [1, 300] })
         : Option User)
```

See "Messages from proto3 source: `schema%`" below.  If you only want a
`CanonicalSchema` value without generating declarations, the parser is also
available as a function: `parseSchema (src : String)` and
`parseMessage (src : String) (name : String)` return
`Except String CanonicalSchema`.  The public encoder, decoder and canonicity
predicate take `CanonicalSchema`; the well-formedness constraint is part of the
type rather than a re-checked side condition.  Use `s.fields` to get the
underlying raw `Schema` for low-level interop.

## Schema source syntax

`SchemaSource.lean` is a small, dependency-free parser for the proto3 subset
that the codec can represent.  It supports:

* `syntax = "proto3";`, `package`, `reserved`, and file/message-level `option`
  statements (accepted and ignored);
* `message` declarations, including nested `message` and `enum` declarations,
  with forward references and lexical type lookup (innermost scope first);
* undeclared type names as references to existing Lean types with a `Proto`
  instance (in the `schema%` command; the pure schema functions reject them);
* fields of scalar type, message type, or enum type (`enum` becomes the
  `int32`-range varint scalar `.enum`);
* `repeated`, `optional` (scalars and enums), and plain labels;
* `oneof` declarations (members are scalars, enums or messages; no nested
  repetitions/oneofs);
* `float`/`double` as aliases for their bit-pattern types `fixed32`/`fixed64`;
* field options `[packed = true]` on packable repeated scalars, plus ignored
  `deprecated` and `json_name`.

Fields may appear in any order: the parser sorts them by field number (the
order `Schema.wf` requires and the encoder emits), and rejects duplicate field
numbers or names, out-of-range numbers, unknown types, recursive message types
(unsupported because `Schema` is a finite tree), and malformed sources.
Unsupported constructs fail with an error: imports, maps, groups, extensions,
`required`, proto2 sources, and `[packed = false]` (canonical repeated scalars
are always packed). `oneof` members cannot be `repeated`, `optional`, `map`,
or nested oneofs, and an empty oneof is rejected.

## Messages from proto3 source: `schema%`

`schema% "..."` parses a proto3 source and declares, for every message in it:

* a `structure` with the proto field names, host-typed fields and proto3 default
  values: `string` → `String`, `bytes` → `Bytes`, `int32`/`sint32` → `Int32`,
  `uint32`/`fixed32`/`sfixed32` → `UInt32` (and the 64-bit counterparts),
  `bool` → `Bool`, `enum` → `Int32`; `repeated T` → `List …`, `optional int32`
  → `Option Int32`, and message fields → `Option M`.  The structure derives
  `Repr, Inhabited`;
* `Name.schema : CanonicalSchema` and the `Proto Name` instance — the same
  declarations `proto_msg` adds, so `Proto.toBytes`/`Proto.ofBytes` apply.

Nested messages become structures under the enclosing message's name
(`message Outer { message Inner { … } }` declares `Outer.Inner`).  Messages are
declared in dependency order, so a message may reference one declared later in
the source.  A type name that is not declared in the source is resolved as a
Lean type in scope that has a `Proto` instance (it must also be `Repr` and
`Inhabited`), so generated structures and hand-written `proto_msg` structures
compose:

```lean
schema% "
  message People { repeated User people = 1; }
"
```

A proto3 `oneof` becomes an `Option` field holding a generated inductive sum
type (`Name.<oneof>_oneof`), with one constructor per member:
`{ contact := some (.email "a") }`.  Absence is `none`; selecting a scalar
default or an empty message member is encoded because the variant itself
carries presence.

Enums become the `int32`-range varint scalar `.enum` (their field type is
`Int32`).  Recursive message types, `optional` message fields, maps, groups,
imports, `required`, proto2 sources and `[packed = false]` are rejected
at elaboration time, as are fields named `schema`/`instProto` (which would
collide with the generated declarations).

The pure `parseSchema`/`parseMessage` functions require self-contained sources
and reject external references; `parseSchemaExpr`/`parseMessageExpr` expose the
unresolved `SchemaExpr` (with `.external` nodes) for tooling.

## Messages as Lean structures: `proto_msg`

The lower-level API hands you `Struct`/`Slot` terms to fill in by position.  For
ordinary use, write an ordinary Lean structure and attach the protobuf metadata
that a structure cannot express — the field numbers, and the proto scalar type
where the host type is ambiguous — with `proto_msg`:

```lean
structure Friend where
  name : String := ""
  id   : Int32  := 0

structure Person where
  name   : String        := ""
  id     : Int32         := 0
  scores : List UInt32   := []
  email  : Option String := none
  friend : Option Friend := none

proto_msg Friend where
  name = 1
  id   = 2

proto_msg Person where
  name   = 1
  id     = 2 as sint32      -- int32 / sint32 / sfixed32 all have host type Int32
  scores = 3
  email  = 4
  friend = 5

def alice : Person := { name := "Al", id := 42, scores := [1, 300] }

#eval Person.schema                       -- [(1, .scalar .string), (2, .scalar .sint32), ...]
#eval Proto.toBytes alice                 -- the canonical bytes
#eval Proto.ofBytes (α := Person) (Proto.toBytes alice)   -- some alice
```

The field *shape* comes from its type: `T` (a host scalar type) is a plain
scalar, `Option T` an `optional` scalar, `Option β` a nested message, `List T`
a repeated scalar, `List β` a repeated message.  A bare `β` (with a `Proto`
instance and an `Inhabited` instance) is also a nested message; it cannot
represent absence, so it is always written (even when it is the empty message)
and an absent field decodes to `Inhabited.default β` — use `Option β` when the
absent field and the empty message must stay distinguishable.  Every structure
field must be listed in `proto_msg`; numbers are sorted, so a structure's
declaration order need not match its field numbers.  Proof-carrying or
dependent fields, type parameters, `extends`, and types that are neither host
scalars nor `Option`/`List`/bare of a `Proto` type are rejected at elaboration
time.

A `oneof` field is attached to a sum-type field in `proto_msg`:

```lean
inductive Contact where
  | email (v : String)
  | phone (v : Int32)

structure Person where
  contact : Option Contact := none

proto_msg Person where
  contact = oneof {
    email = 3
    phone = 4 as sint32
  }
```

If the structure field is `Option Contact`, absence is `none`; if it is a bare
`Contact`, the oneof is required: encoding always writes one member and
decoding bytes with no member present fails.  The sum type must be a
non-parameterized inductive with one payload argument per constructor.

`proto_msg` adds `Person.schema : CanonicalSchema` (the wire contract) and an
instance of the `Proto` class (`schema`, `toStruct : α → Struct schema.fields`,
`ofMsg : Msg → Option α`).  Encoding goes through the same `Struct`/`build`
path, so `Struct.toMsg_canon` still discharges canonicity and the generated
`toStruct` carries no proof obligation; the generic `Proto.toBytes`/
`Proto.ofBytes` are thin wrappers over `encode`/`decode`.  Decoding goes the
other way: `Host.decode` inverts `Host.encode` (`Host.encode_decode`) and the
generated `ofMsg` reads each field by number, filling absent plain scalars
with their proto3 default.

## The verified interface

The codec is presented in layers, so that the proofs can talk about the codec
and the API about canonical messages:

| layer | type | role |
|---|---|---|
| `encodeMsg : CanonicalSchema → Msg → Bytes` | total | encodes any message; only correct on canonical ones |
| `decodeBodyRaw : Schema → Nat → ByteList → Option Msg` | strict | raw decoder entry point, well-founded recursion on the buffer length |
| `decodeBodyCanon : CanonicalSchema → Bytes → Option Msg` | strict | `decodeBodyRaw` on the list view, then `canonMsg` re-validation |
| `encode` / `decode` | `CanonicalMsg s ↔ Bytes` | the verified API |
| `build : CanonicalSchema → Struct s.fields → CanonicalMsg s` | total | the construction API (see below) |

The underlying recursive engine over raw `Schema`s is exposed with explicit
`Raw` names (`canonMsgRaw`, `encodeMsgRaw`, `decodeBodyRaw`,
`decodeBodyCanonRaw`); it is what nested `FieldTy.message` / `ElemTy.message`
fields use internally.  Public schema construction and the verified API use
`CanonicalSchema`.

`CanonicalMsg s` is `CanonMsg s.fields`, where `CanonMsg` is the structure
`{ val : Msg // canonMsgRaw s val = true }`.  A non-canonical value cannot even
be passed to `encode`; `decode` returns `Option (CanonicalMsg s)` and is
therefore total with no separate validity check at the call site.  Defining the
certified form for a raw `Schema` (`CanonMsg`) is what lets nested messages —
whose schema is stored raw in `FieldTy.message` — carry their own proof.

For any canonical message:

```lean
example (m : CanonicalMsg userSchema) : decode userSchema (encode userSchema m) = some m :=
  decode_encode m

example (b : Bytes) (m : CanonicalMsg userSchema) :
    (decode userSchema b = some m) ↔ (encode userSchema m = b) :=
  decode_eq_some_iff userSchema b m
```

The second is the sharp form of "strict": the decoder's accepted set is *exactly*
the image of the encoder, and each accepted byte string has a unique preimage.

## Canonical form

A schema is a list of numbered fields; a field type is `scalar st`,
`message schema`, `repeated t` or `optional st`. A message is a list of
`(fieldNumber, value)` entries; a repeated field is written as adjacent entries
sharing its number, and a packed run as one `.repeated` entry.

| rule | enforced by |
|---|---|
| field numbers strictly increasing (equal only for repeated fields) | `sortedOk` |
| no default-valued plain scalars (`0`, `false`, `""`, empty bytes, enum 0) | `canonField` |
| `optional` scalars always encoded, defaults included | `canonField` |
| at most one member of each `oneof` group; scalar defaults encoded when selected | `oneofOk`, `canonField` |
| packable repeated scalars: exactly one packed run, never empty | `canonRep` |
| repeated strings/bytes/messages: one length-delimited occurrence per element | `canonRep`, `FieldTy.isMulti` |
| nested messages canonical recursively; every field number known | `fieldsOk` |
| repeated fields range over scalars/messages only; invalid repetitions are unrepresentable | `ElemTy` |
| schema field numbers positive, bounded and strictly increasing | `CanonicalSchema` (proved by `schema%` / `parseSchema`, required by the public API) |
| `bool` ∈ {0, 1}; integers in their declared range | `SVal.ok`, `inRange` |
| `int32`/`enum` sign-extended to 64 bits on the wire; `sint*` zigzag | `inRange`, `Encode` |
| strings valid UTF-8 (no overlong forms, no surrogates) | `utf8Valid` (= Lean core's `ByteArray.validateUTF8`) |
| minimal varints; exactly 4/8 bytes for `fixed32`/`fixed64` | `Wire.lean` |
| over-long varints, unpacked runs, unknown fields, wrong order, duplicates, trailing bytes rejected | `decodeBodyRaw` |

## Scope

This is a codec model, not a protobuf compiler: schemas can be written either
as Lean values, in the proto3 source syntax above, or attached to a hand-written
Lean structure with `proto_msg`.  The last of these is the only thing that emits
declarations, and it emits just the schema definition and the `Proto` instance
for a structure you wrote yourself — never the message type, so names,
docstrings and field types stay hand-written Lean.  There is no `.proto` to
structure generator, and no JSON/text format.

Deliberately out of scope:

* **Maps** — a canonical map needs a total order on keys, and that ordering
  interacts with default omission in ways worth their own proof. (The reference
  CER spec excludes them too.)
* **Groups** — not modelled.  `oneof` is modelled as a group of numbered
  singular fields (with at most one present per message).
* **`float`/`double`** — represented by their IEEE-754 bit patterns, spelled
  `fixed32`/`fixed64`. Deterministic proto3 does not canonicalise `NaN` payloads
  or `-0.0`, so preserving bits is the only choice that keeps a bijection.
* **Unknown-field preservation, extensions, wire compatibility** — with ordinary
  protobuf data this decoder will often reject rather than decode; that is the
  point, not a defect.

`encodeMsg` is total and returns `[]` on malformed input; well-definedness is a
hypothesis (`canonMsg`), not a check inside the encoder.

## What is proved

**Wire level** (`Wire.lean`) — `varintDecode_encode` (decode inverts the minimal
encoding, for every `n`), `varintDecode_sound` (successful decode implies the
input *is* the minimal encoding), `leRead_leBytes`/`leRead_bytes` (fixed-width
round trips), `split_sound`/`split_of_length` (length prefixes).

**Payloads** (`PayloadProofs.lean`) — `parseScalarPayload_sound`/`_complete`,
`parseLen_sound`/`_complete`, `unpack_sound`/`unpack_complete`: the scalar,
length-delimited and packed-run codecs are inverse on canonical payloads.
`parsePiece_full_sound` and `parsePiece_complete` lift this to whole fields and
carry the matching encoder equation.

**Decoder** (`DecoderProofs.lean`, `Bijection.lean`)

| theorem | statement |
|---|---|
| `decodeBodyRaw_sound` | accepted bytes re-encode to themselves |
| `decodeBodyRaw_complete` | every canonical encoding is accepted and recovered (given `orderOk`) |
| `decodeBodyCanon_encodeMsg` | the strict top-level decoder inverts `encodeMsg` |
| `decode_injective` | at most one message decodes from any byte string |
| `decode_eq_some_iff` | accepted set = image of `encode`, preimage unique |

## Design notes

**Schema constraints live in the schema type.**  A field type is either a
scalar, a message, an explicitly present scalar, or a repetition of an
`ElemTy` — whose constructors are only `scalar` and `message`.  Invalid
repetitions such as `repeated optional int32` or `repeated repeated` therefore
cannot be constructed, which removes whole families of impossible cases from
the encoder/decoder proofs.  The remaining well-formedness constraints
(positive, bounded, strictly increasing field numbers, recursively well-formed
nested messages) are collected in `CanonicalSchema`, which bundles a schema
with a proof of `Schema.wf`.  `parseSchema`/`parseMessage` return it directly,
`schema%` declares a structure together with its `CanonicalSchema` (and
`Proto` instance), external type references in `schema%` must have `Proto`
instances, and the public codec API takes `CanonicalSchema`, so callers do not
re-check well-formedness.  The recursive
core proofs still work on the underlying `Schema` (nested fields store raw
schemas in `FieldTy.message`/`ElemTy.message`), which is why the raw engine
functions carry explicit `Raw` names.

**Messages are built correct by construction.**  `decode` is one producer of
`CanonicalMsg`; `Build.lean` is the other, and it takes *data* rather than
bytes.  A `Slot ty` describes what one field of type `ty` can hold (indexed by
`ty`, with packed/unpacked repeated scalars separated by the index), and
`Struct s` is a field chain indexed by the schema itself, so field order,
field count, known-field-ness, types and multiplicity are properties of the
term, not runtime checks.  The user supplies host values (`String`, `UInt32`,
`Int32`, `Bool`, ...) through the `Slot` smart constructors; `Host.encode`
maps them to `SVal` with `Host.encode_ok`, and the constructors turn proto3
defaults into absence (`Slot.uint32 0` is `none`).  `Struct.toMsg_canon`
proves once, for every well-formed schema, that the assembled message is
canonical, and `build s x` applies it to a `CanonicalSchema`; no proof
obligation reaches the caller.  Schema `wf` is consumed here (positivity and
strict increase of field numbers) — the codec proofs themselves do not need it.

**Canonicity is a predicate, not a normalisation function.**
`canonMsg s : Msg → Bool` characterises legal values, and the theorems are stated
at `{m // canonMsg s m}`. Since sortedness and default-omission are hypotheses,
the encoder never sorts or repairs anything, and the round-trip proof is a
structural induction rather than an argument about a sorting algorithm. The price
is that the encoder is only *correct* on canonical inputs — which is exactly what
the subtype enforces.

**Repeated fields are one entry per element.** For packable scalars a repeated
field is a single packed entry; for strings, bytes and messages it is a run of
adjacent entries with the same field number. The decoder therefore never *merges*
occurrences: it conses each parsed element and requires that non-increasing field
numbers occur only on repeated fields. An earlier design merged during parsing,
which complicated both the decoder and its proof considerably.

**Termination is well-founded recursion on the buffer length.**
`decodeBodyRaw` recurses on a *suffix* of its input rather than on a subterm, so no structural
decrease is available — but no fuel argument is needed either: every parse step
consumes at least one byte (`varintDecode_lt`, `leRead`, `split`), so both the
remaining buffer and a nested message's chunk are strictly shorter than the
buffer being parsed. Both `decodeBodyRaw` and `unpackAux` are therefore declared
`termination_by b.length`, and `decreasing_by` discharges the two obligations
from the "returns a suffix" lemmas `parsePiece_snd_lt` and `parsePiece_chunk_le`.
An earlier version threaded an explicit
`Nat` fuel instead, which made every completeness statement carry a
`(encodeMsg s m).length ≤ fuel` hypothesis for no mathematical gain.

**The one real proof obstacle** is an elaborator problem, not a mathematical one.
`decodeBodyRaw` matches on the byte list, so its equation lemma only fires when the
buffer is *syntactically* a cons. Completeness must evaluate it at
`encodeMsgRaw s m`, which is an **append** built by a `brecOn` recursion — and the
key prefix `varintEncode key` is not syntactically a cons either, so `rw`/`simp`
refuse to reduce the `match`.

The fix is one generic unfolding lemma,

```lean
theorem decodeBodyRaw_key (s last key ty pr k1 ks rest)
    (hk : varintEncode key = k1 :: ks) (hfind : findField s (key / 8) = some ty)
    (hpiece : parsePiece ty (key % 8) rest = some pr) ... :
    decodeBodyRaw s last (k1 :: (ks ++ rest)) = ...decoder step...
```

after which completeness is routine: destruct `varintEncode key` into `k1 :: ks`
(`varintEncode_nonempty` eliminates the empty case), reassociate the append into
cons form, apply `decodeBodyRaw_key` with the `findField` and `parsePiece` equations
that the branch already knows, and discharge one goal per field type with
`parsePiece_complete` plus the induction hypothesis.

## Tests

`Tests.lean` runs 100 checks at compile time; a failing check fails the build.
It is part of the library target (`globs` in `lakefile.toml`) but is not
imported by `CanonicalProtobuf`, so `import CanonicalProtobuf` neither exposes
the fixtures nor runs `#eval`.

```
ok: person encodes to the expected bytes
ok: person round-trips
ok: default scalar is not canonical
ok: optional zero encodes its presence
ok: over-long varint is rejected
ok: wrong field order is rejected
ok: non-canonical nested message is rejected
ok: min int32 is a ten-byte sign-extended varint
ok: sint32 zigzags -150 to 300
ok: fixed32 is little-endian
ok: invalid UTF-8 is not canonical
...
```

They cover round trips (including empty nested messages), default omission versus
explicit `optional` presence, sign-extended `int32`, zigzag `sint32`,
little-endian `fixed32`, `bool` range checks, UTF-8 validation, out-of-range
integers, and rejection of over-long varints, unknown fields, wrong field order,
unpacked runs, truncated payloads and non-canonical nesting.  The schema source
tests additionally parse the README's `Friend`/`Person` example, nested types,
enums, comments and field sorting, reusing an existing `CanonicalSchema` as a field type
(both inside nested declarations and through a local parameter), and check that
recursive, unknown, duplicate, map, proto2 and non-canonical (`packed = false`)
sources are rejected.
