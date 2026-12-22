/-
  Canonical Protobuf: the canonical encoder.
-/
import CanonicalProtobuf.Model

namespace CanonicalProto

/-- The field key: `(number << 3) | wireType`. -/
def keyBytes (num : Nat) (wt : WireType) : ByteList :=
  varintEncode (num * 8 + wt.code)

/-- Payload of a scalar, including the length prefix for string/bytes. -/
def payloadOf (st : ScalarTy) (v : SVal) : ByteList :=
  match st.cls, v with
  | .varint, .n n => varintEncode n
  | .i32, .n n => leBytes 4 n
  | .i64, .n n => leBytes 8 n
  | .len, .s b => varintEncode b.size ++ b.toByteList
  | _, _ => []

/-- Payload of one element inside a packed run (no length prefix). -/
def packedOf (st : ScalarTy) (v : SVal) : ByteList :=
  match st.cls, v with
  | .varint, .n n => varintEncode n
  | .i32, .n n => leBytes 4 n
  | .i64, .n n => leBytes 8 n
  | _, _ => []

/-- Concatenated payloads of a packed run. -/
def packConcat (st : ScalarTy) : List SVal → ByteList
  | [] => []
  | v :: vs => packedOf st v ++ packConcat st vs

mutual
/-- Encode a canonical message against the raw schema representation. -/
def encodeMsgRaw (s : Schema) : Msg → ByteList
  | [] => []
  | (num, v) :: rest =>
      (match findField s num with
       | some ty => encodeField num ty v
       | none => []) ++ encodeMsgRaw s rest
/-- Encode one field occurrence. -/
def encodeField (num : Nat) : (ty : FieldTy) → Val → ByteList
  | .scalar st, .scalar sv => keyBytes num st.wire ++ payloadOf st sv
  | .optional st, .scalar sv => keyBytes num st.wire ++ payloadOf st sv
  | .message s, .message m =>
      keyBytes num .len ++ varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | .oneof _ (.scalar st), .scalar sv => keyBytes num st.wire ++ payloadOf st sv
  | .oneof _ (.message s), .message m =>
      keyBytes num .len ++ varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | .repeated (.scalar st), .repeated vs =>
      if st.packable then
        keyBytes num .len ++ varintEncode (packConcat st vs).length ++ packConcat st vs
      else []
  | .repeated t, v => keyBytes num .len ++ elemPayload t v
  | _, _ => []
/-- Length-delimited payload of one repeated element (one occurrence each). -/
def elemPayload : (t : ElemTy) → Val → ByteList
  | .scalar st, .scalar sv => payloadOf st sv
  | .message s, .message m =>
      varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | _, _ => []
end

/-- The public encoder: raw `Msg` to a `ByteArray`.  Total; correct on
canonical messages (`canonMsg s m = true`). -/
def encodeMsg (s : CanonicalSchema) (m : Msg) : Bytes := (encodeMsgRaw s.fields m).toBytes

end CanonicalProto
