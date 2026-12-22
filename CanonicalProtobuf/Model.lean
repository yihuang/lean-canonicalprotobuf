/-
  Canonical Protobuf: the data model.

  ## Design

  A protobuf *schema* is a list of numbered fields.  A field type is a scalar,
  a nested message, a repeated field whose element type is a scalar or a
  message, or an explicitly-present (`optional`) scalar.

  The value of a message is a list of `(fieldNumber, value)` entries.  Repeated
  fields are represented by *one entry per element*: a run of adjacent entries
  that all carry the same field number.  This makes the canonical byte layout
  literally a flattening of the value:

  * every canonical message has non-decreasing field numbers,
  * two adjacent entries may share a number only for a repeated field (and
    then the elements are, by canonicity, all encoded the same way),
  * plain scalars are never encoded when they hold their default value,
  * `optional` scalars and selected `oneof` members are encoded whenever
    present, even if zero; at most one entry of each `oneof` group may appear,
  * packable repeated scalars are encoded as one *packed* length-delimited run,
  * repeated strings, bytes and messages use one length-delimited occurrence
    per element,
  * nested messages are canonical recursively,
  * strings must be valid UTF-8,
  * numeric values must lie in the canonical range of their declared type.

  Maps are deliberately excluded (as in the reference CER specification),
  because their canonical form needs a total order on keys; see README.md.

  Floating point is represented by its raw bit pattern (`fixed32`/`fixed64`):
  proto3's "deterministic" serialisation does not canonicalise `NaN` payloads
  or `-0.0`, so preserving the bits is the only choice that keeps a genuine
  bijection.  `float`/`double` fields are therefore `fixed32`/`fixed64`.
-/
import CanonicalProtobuf.Wire

namespace CanonicalProto

/-! ### Wire and scalar types -/

inductive WireType where
  | varint
  | i64
  | len
  | i32
deriving Repr, DecidableEq

def WireType.code : WireType → Nat
  | .varint => 0
  | .i64 => 1
  | .len => 2
  | .i32 => 5

inductive ScalarTy where
  | int32 | int64 | uint32 | uint64 | sint32 | sint64
  | fixed32 | fixed64 | sfixed32 | sfixed64
  | bool | enum | string | bytes
  | /-- An unbounded minimal varint: byte-identical to `uint64` below 2^64, with no range
    restriction. -/
    uvarint
deriving Repr, DecidableEq

inductive SClass where
  | varint | i32 | i64 | len
deriving Repr, DecidableEq

def ScalarTy.cls : ScalarTy → SClass
  | .int32 | .int64 | .uint32 | .uint64 | .sint32 | .sint64 | .bool | .enum | .uvarint => .varint
  | .fixed32 | .sfixed32 => .i32
  | .fixed64 | .sfixed64 => .i64
  | .string | .bytes => .len

def ScalarTy.wire (st : ScalarTy) : WireType :=
  match st.cls with
  | .varint => .varint
  | .i32 => .i32
  | .i64 => .i64
  | .len => .len

/-- Packable scalars: everything except `string` and `bytes`. -/
def ScalarTy.packable (st : ScalarTy) : Bool :=
  match st.cls with
  | .varint | .i32 | .i64 => true
  | .len => false

/-- The canonical value range of a scalar type.  Signed 32-bit types are
sign-extended to 64 bits on the wire, `sint*` types hold zigzag values. -/
def ScalarTy.inRange (st : ScalarTy) (n : Nat) : Bool :=
  match st with
  | .int32 | .enum =>
      decide (n < 2 ^ 31) || (decide (2 ^ 64 - 2 ^ 31 ≤ n) && decide (n < 2 ^ 64))
  | .uint32 | .sint32 | .fixed32 | .sfixed32 => decide (n < 2 ^ 32)
  | .uint64 | .int64 | .sint64 | .fixed64 | .sfixed64 => decide (n < 2 ^ 64)
  | .uvarint => true
  | .bool => decide (n = 0) || decide (n = 1)
  | .string | .bytes => true

/-! ### UTF-8 validation

Strings are stored as their UTF-8 bytes; canonicity demands a well-formed UTF-8
sequence.  The decision is delegated to Lean's own validator
(`ByteArray.validateUTF8`), so no UTF-8 rules are re-implemented here. -/

/-- Whether a byte string is valid UTF-8 (Lean core's decision procedure). -/
def utf8Valid (b : Bytes) : Bool := b.validateUTF8

theorem utf8Valid_eq_true_iff {b : Bytes} : utf8Valid b = true ↔ b.IsValidUTF8 :=
  ByteArray.validateUTF8_eq_true_iff

/-- A `String`'s own UTF-8 encoding is valid: it is `String`'s built-in
well-formedness invariant. -/
theorem utf8Valid_ofString (s : String) : utf8Valid s.toUTF8 = true := by
  rw [utf8Valid, ByteArray.validateUTF8_eq_true_iff, String.toUTF8_eq_toByteArray]
  exact s.isValidUTF8

/-! ### Values and schemas -/

/-- Wire-level scalar value: a 64-bit pattern or an opaque byte sequence. -/
inductive SVal where
  | n (v : Nat)
  | s (v : Bytes)
deriving Repr, DecidableEq

/-- A protobuf value: a scalar, a nested message, or a packed run of scalars
(the value of a repeated numeric field). -/
inductive Val where
  | scalar (v : SVal)
  | message (m : List (Nat × Val))
  | repeated (vs : List SVal)
deriving Repr

abbrev Msg := List (Nat × Val)

mutual
/-- A field type.  A nested message type carries its own schema.  A `oneof`
field is one member of a group: `group` identifies the group within its
enclosing message schema (wire bytes do not depend on the group id), and the
member is either a scalar or a message. -/
inductive FieldTy where
  | scalar (st : ScalarTy)
  | message (s : List (Nat × FieldTy))
  | repeated (t : ElemTy)
  | optional (st : ScalarTy)
  | oneof (group : Nat) (member : MemberTy)
deriving Repr

/-- Element type of a repeated field.  Only scalars and messages can be
repeated, so an ill-formed repetition cannot be represented at all. -/
inductive ElemTy where
  | scalar (st : ScalarTy)
  | message (s : List (Nat × FieldTy))
deriving Repr

/-- Element type of a oneof member.  A oneof member cannot be repeated. -/
inductive MemberTy where
  | scalar (st : ScalarTy)
  | message (s : List (Nat × FieldTy))
deriving Repr
end

abbrev Schema := List (Nat × FieldTy)

/-- Field lookup by number (first match; well-formed schemas are duplicate-free). -/
def findField (s : Schema) (num : Nat) : Option FieldTy :=
  match s.find? (fun p => p.1 == num) with
  | some p => some p.2
  | none => none

/-- The wire type a field's payload uses. -/
def FieldTy.expectedWire : FieldTy → WireType
  | .scalar st => st.wire
  | .optional st => st.wire
  | .message _ => .len
  | .repeated _ => .len
  | .oneof _ (.scalar st) => st.wire
  | .oneof _ (.message _) => .len

/-- Repeated fields whose elements use one occurrence each (strings, bytes,
messages) occupy several adjacent entries with the same field number.
Packed repeated fields have a single entry and are therefore not `isMulti`. -/
def ElemTy.isMulti : ElemTy → Bool
  | .scalar st => !st.packable
  | .message _ => true

def FieldTy.isMulti : FieldTy → Bool
  | .repeated t => t.isMulti
  | _ => false

/-- The oneof group a field belongs to, if any. -/
def FieldTy.group? : FieldTy → Option Nat
  | .oneof g _ => some g
  | _ => none

/-! ### Well-formedness -/

mutual
/-- Field numbers are positive, below `2^29`, strictly increasing, and every
field type is itself well formed. -/
def Schema.wf : Schema → Bool
  | [] => true
  | (num, ty) :: rest =>
      decide (1 ≤ num) && decide (num < 2 ^ 29) &&
      rest.all (fun p => decide (num < p.1)) && FieldTy.wf ty && Schema.wf rest
def FieldTy.wf : FieldTy → Bool
  | .scalar _ => true
  | .optional _ => true
  | .message s => Schema.wf s
  | .repeated t => ElemTy.wf t
  | .oneof _ m => MemberTy.wf m
def ElemTy.wf : ElemTy → Bool
  | .scalar _ => true
  | .message s => Schema.wf s
def MemberTy.wf : MemberTy → Bool
  | .scalar _ => true
  | .message s => Schema.wf s
end

/-- A schema together with a proof of `Schema.wf`.  The canonical-schema
constraint lives in the type: callers that take a `CanonicalSchema` need not
carry or re-check well-formedness side conditions. -/
structure CanonicalSchema where
  fields : Schema
  wf : Schema.wf fields = true

/-- Components of a well-formed schema: the head field is positive, bounded,
well-formed, the tail is well-formed, and the head number is smaller than every
later field number. -/
theorem Schema.wf_cons {num : Nat} {ty : FieldTy} {rest : Schema}
    (h : Schema.wf ((num, ty) :: rest) = true) :
    1 ≤ num ∧ num < 2 ^ 29 ∧ FieldTy.wf ty = true ∧ Schema.wf rest = true ∧
      ∀ p ∈ rest, num < p.1 := by
  simp only [Schema.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hpos, hbound⟩, hlt⟩, hty⟩, hrest⟩ := h
  exact ⟨hpos, hbound, hty, hrest, fun p hp => hlt p hp⟩

/-- `isMulti` of the field with the given number (false if unknown). -/
def isMultiField (s : Schema) (num : Nat) : Bool :=
  match findField s num with
  | some ty => ty.isMulti
  | none => false

/-! ### Canonicality -/

def SVal.ok (st : ScalarTy) : SVal → Bool
  | .n v =>
      (match st.cls with
       | .varint => true
       | .i32 => decide (v < 2 ^ 32)
       | .i64 => decide (v < 2 ^ 64)
       | .len => false) && st.inRange v
  | .s b =>
      (match st.cls with
       | .len => true
       | _ => false) &&
      (match st with
       | .string => utf8Valid b
       | _ => true)

def SVal.isDefault : SVal → Bool
  | .n v => v == 0
  | .s b => b.isEmpty

mutual
/-- All field numbers are positive. -/
def numsOk : Msg → Bool
  | [] => true
  | (n, _) :: rest => decide (1 ≤ n) && numsOk rest
/-- Field numbers are non-decreasing; equal neighbours only for multi-occurrence
(repeated) fields. -/
def sortedOk (s : Schema) : Msg → Bool
  | [] => true
  | [_] => true
  | (n, _) :: rest@(_ :: _) =>
      (match rest with
       | (n', _) :: _ => decide (n < n') || (decide (n = n') && isMultiField s n)
       | [] => true) &&
      sortedOk s rest
/-- Every field is known to the schema and its value is canonical. -/
def fieldsOk (s : Schema) : Msg → Bool
  | [] => true
  | (n, v) :: rest =>
      (match findField s n with
       | some ty => canonField ty v
       | none => false) &&
      fieldsOk s rest
/-- Canonical value for a single field occurrence. -/
def canonField : FieldTy → Val → Bool
  | .scalar st, .scalar sv => sv.ok st && !sv.isDefault
  | .optional st, .scalar sv => sv.ok st
  | .message s, .message m => canonMsgRaw s m
  | .oneof _ (.scalar st), .scalar sv => sv.ok st
  | .oneof _ (.message s), .message m => canonMsgRaw s m
  | .repeated t, v => canonRep t v
  | _, _ => false
/-- Canonical value of a repeated field: a nonempty packed run for packable
numeric scalars, one element otherwise. -/
def canonRep : ElemTy → Val → Bool
  | .scalar st, .repeated vs => st.packable && !vs.isEmpty && vs.all (fun sv => sv.ok st)
  | .scalar st, .scalar sv => !st.packable && sv.ok st
  | .message s, .message m => canonMsgRaw s m
  | _, _ => false
/-- At most one entry of each oneof group appears in a message.  `used` is the
list of group ids already seen to the left of the current entry; this
left-to-right formulation matches the order in which messages are built and
decoded. -/
def oneofOkFrom (s : Schema) : List Nat → Msg → Bool
  | _, [] => true
  | used, (n, _) :: rest =>
      match findField s n with
      | some (.oneof g _) => !used.contains g && oneofOkFrom s (g :: used) rest
      | _ => oneofOkFrom s used rest

/-- At most one entry of each oneof group appears in a message. -/
def oneofOk (s : Schema) (m : Msg) : Bool := oneofOkFrom s [] m
/-- A canonical message, for the raw schema representation. -/
def canonMsgRaw (s : Schema) : Msg → Bool
  | m => numsOk m && sortedOk s m && fieldsOk s m && oneofOk s m
end

/-- A canonical message of a canonical schema. -/
def canonMsg (s : CanonicalSchema) : Msg → Bool := canonMsgRaw s.fields

/-- A message together with a proof that it is canonical for a raw schema.
This is the form nested messages need, since `FieldTy.message` stores a raw
`Schema`. -/
structure CanonMsg (s : Schema) where
  val : Msg
  canon : canonMsgRaw s val = true

/-- A canonical message of a canonical schema: the `CanonMsg` of its fields. -/
abbrev CanonicalMsg (s : CanonicalSchema) := CanonMsg s.fields

end CanonicalProto
