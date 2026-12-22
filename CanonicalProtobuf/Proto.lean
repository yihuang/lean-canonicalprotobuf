/-
  Canonical Protobuf: the user-facing message interface.

  `Proto α` bundles the three things a user-defined message type needs:

  * `schema` — its canonical schema (the wire contract);
  * `toStruct` — how to build a `Struct` (hence a canonical message) from a
    value of `α`; this is the only direction that matters for encoding, and it
    is proof-free because `Struct.toMsg_canon` already handles canonicity;
  * `ofMsg` — how to read a value of `α` back from a decoded raw message.

  `proto_msg` (in `ProtoMsg.lean`) generates an instance of this class for a
  hand-written Lean structure, so the structure's names, types and docstrings
  stay ordinary Lean declarations and only the protobuf metadata (field
  numbers, ambiguous scalar types) is supplied separately.

  The field-level helpers below are the building blocks the generated
  `toStruct`/`ofMsg` terms are made of.
-/
import CanonicalProtobuf.Bijection
import CanonicalProtobuf.Build

namespace CanonicalProto

/-- A type with a canonical protobuf wire format. -/
class Proto (α : Type) where
  /-- The wire contract: field numbers and types. -/
  schema : CanonicalSchema
  /-- Build the typed field structure from a value. -/
  toStruct : α → Struct schema.fields
  /-- Read a value back from a decoded message. -/
  ofMsg : Msg → Option α

/-- Encode a value as canonical protobuf bytes. -/
def Proto.toBytes {α : Type} [p : Proto α] (x : α) : Bytes :=
  encode p.schema (build p.schema (p.toStruct x))

/-- Decode canonical protobuf bytes into a value; `none` if the bytes are not
canonical for the schema, or if a field value is out of its host range. -/
def Proto.ofBytes {α : Type} [p : Proto α] (b : Bytes) : Option α :=
  match decode p.schema b with
  | none => none
  | some m => p.ofMsg m.val

/-! ### Oneof helpers -/

/-- Non-dependent `Option` case split at `Type` (avoids universe-level plumbing
in generated terms). -/
def oneofOptionCases (α R : Type) (o : Option α) (noneBranch : R) (someBranch : α → R) : R :=
  match o with
  | none => noneBranch
  | some x => someBranch x


/-- Fold one member field decoder into a oneof group state.  Absent members
preserve the state, the first present member selects its constructor, and a
second present member or a malformed payload makes the whole decode fail. -/
def oneofStep {V P : Type} (ctor : P → V) :
    Option (Option V) → Option (Option P) → Option (Option V)
  | some none, some none => some none
  | some none, some (some x) => some (some (ctor x))
  | some (some v), some none => some (some v)
  | _, _ => none

/-- Finish a required (bare sum-type) oneof: absence is rejected. -/
def oneofFinishRequired {V : Type} : Option (Option V) → Option V
  | some (some v) => some v
  | _ => none

/-- The slot of a oneof scalar member from an `Option` payload. -/
def oneofScalarSlot {g : Nat} {st : ScalarTy} :
    Option (Host st) → Slot (.oneof g (.scalar st)) :=
  Slot.oneofScalarOption

/-- The slot of a oneof message member from an `Option` payload. -/
def oneofMessageSlot {g : Nat} {α : Type} (inst : Proto α) :
    Option α → Slot (.oneof g (.message inst.schema.fields))
  | none => .oneofMessage none
  | some y =>
      .oneofMessage (some (Struct.toCanonMsg inst.schema.fields inst.schema.wf
        (inst.toStruct y)))

/-! ### Field lookup -/

/-- The first entry with the given field number. -/
def lookupVal? (m : Msg) (n : Nat) : Option Val :=
  match m.find? (fun e => e.1 == n) with
  | some e => some e.2
  | none => none

/-- Every entry with the given field number, in order. -/
def lookupVals (m : Msg) (n : Nat) : List Val :=
  m.filterMap (fun e => if e.1 == n then some e.2 else none)

/-- `Option` sequencing for generated `ofMsg` terms: `seqOpt α β a k` runs `k`
on the value of `a`, and is `none` when `a` is `none`. -/
def seqOpt (α β : Type) (a : Option α) (k : α → Option β) : Option β :=
  match a with
  | none => none
  | some x => k x

/-! ### Field decoders (building blocks of a generated `ofMsg`) -/

/-- Decode a plain scalar field: an absent field is its proto3 default. -/
def decodeScalarField (st : ScalarTy) (n : Nat) (m : Msg) : Option (Host st) :=
  match lookupVal? m n with
  | none => some (Host.default st)
  | some (.scalar sv) => Host.decode st sv
  | some _ => none

/-- Decode an `optional` scalar field: absence is `none`. -/
def decodeOptionalField (st : ScalarTy) (n : Nat) (m : Msg) : Option (Option (Host st)) :=
  match lookupVal? m n with
  | none => some none
  | some (.scalar sv) => (Host.decode st sv).map some
  | some _ => none

/-- Decode a nested message field: absence is `none`. -/
def decodeMessageField (α : Type) (inst : Proto α) (n : Nat) (m : Msg) :
    Option (Option α) :=
  match lookupVal? m n with
  | none => some none
  | some (.message sub) => (inst.ofMsg sub).map some
  | some _ => none

/-- Decode a bare (non-`Option`) message field: an absent field decodes to
`dflt`.  A bare field type cannot represent absence, so decoding is lossy for
messages that omit it; encoding always writes the field. -/
def decodeMessageFieldDefault (α : Type) (inst : Proto α) (dflt : α) (n : Nat) (m : Msg) :
    Option α :=
  match lookupVal? m n with
  | none => some dflt
  | some (.message sub) => inst.ofMsg sub
  | some _ => none

/-- Decode a repeated scalar field: a packed run or one entry per element. -/
def decodeRepeatedField (st : ScalarTy) (n : Nat) (m : Msg) : Option (List (Host st)) :=
  go (lookupVals m n)
where
  go : List Val → Option (List (Host st))
  | [] => some []
  | .repeated run :: rest =>
      match run.mapM (Host.decode st), go rest with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none
  | .scalar sv :: rest =>
      match Host.decode st sv, go rest with
      | some x, some ys => some (x :: ys)
      | _, _ => none
  | .message _ :: _ => none

/-- Decode a repeated nested-message field. -/
def decodeMessageListField (α : Type) (inst : Proto α) (n : Nat) (m : Msg) :
    Option (List α) :=
  (lookupVals m n).mapM fun v =>
    match v with
    | .message sub => inst.ofMsg sub
    | _ => none

/-! ### Slot builders (building blocks of a generated `toStruct`) -/

/-- The slot of a nested-message field from an optional value. -/
def messageSlot {α : Type} (inst : Proto α) (x : Option α) :
    Slot (.message inst.schema.fields) :=
  match x with
  | none => .message none
  | some y =>
      .message (some (Struct.toCanonMsg inst.schema.fields
        inst.schema.wf (inst.toStruct y)))

/-- The slot of a bare (non-`Option`) message field: the field is always present. -/
def messageSlotPresent {α : Type} (inst : Proto α) (x : α) :
    Slot (.message inst.schema.fields) :=
  .message (some (Struct.toCanonMsg inst.schema.fields inst.schema.wf (inst.toStruct x)))

/-- The slot of a repeated nested-message field. -/
def messagesSlot {α : Type} (inst : Proto α) (xs : List α) :
    Slot (.repeated (.message inst.schema.fields)) :=
  .repMessage (xs.map fun y =>
    Struct.toCanonMsg inst.schema.fields inst.schema.wf (inst.toStruct y))

end CanonicalProto
