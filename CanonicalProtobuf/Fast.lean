/-
  Canonical Protobuf: `@[csimp]` ByteArray-backed encoder.

  The wire model in `Wire.lean`/`Encode.lean`/`Decode.lean` uses `ByteList`
  (`List UInt8`) because it makes the bijection proof structural.  This module
  provides equivalent implementations that build and consume `ByteArray`
  directly; the equality theorems are attached with `@[csimp]`, so compiled
  code uses the ByteArray versions while all theorem statements stay on the
  simple list model.
-/
import CanonicalProtobuf.DecoderProofs

namespace CanonicalProto

/-! ### `ByteArray` list-view helpers -/

@[simp] private theorem toByteList_push (b : Bytes) (x : UInt8) :
    Bytes.toByteList (b.push x) = Bytes.toByteList b ++ [x] := by
  simp [Bytes.toByteList, ByteArray.data_push, Array.toList_push]

@[simp] private theorem toByteList_append (a b : Bytes) :
    Bytes.toByteList (a ++ b) = Bytes.toByteList a ++ Bytes.toByteList b := by
  simp [Bytes.toByteList]

/-- Push one byte and keep the accumulator marked linear, so a copy of the
global output buffer is caught by `LEAN_ABORT_ON_NONLINEAR=1`. -/
@[inline] private def pushByteLinear (b : Bytes) (x : UInt8) : Bytes :=
  (b.push x).markLinear

/-- Append bytes and keep the accumulator marked linear. -/
@[inline] private def appendLinear (a b : Bytes) : Bytes :=
  (a ++ b).markLinear

/-- A fresh linear output buffer.  It takes a dummy argument so Lean generates a
call (and a fresh, uniquely owned `ByteArray`) each time instead of caching one
shared global constant. -/
@[inline] private def emptyLinear (_ : Unit := ()) : Bytes :=
  ByteArray.empty.markLinear

@[simp] private theorem toByteList_pushByteLinear (b : Bytes) (x : UInt8) :
    Bytes.toByteList (pushByteLinear b x) = Bytes.toByteList b ++ [x] := by
  simp [pushByteLinear, toByteList_push]

@[simp] private theorem toByteList_appendLinear (a b : Bytes) :
    Bytes.toByteList (appendLinear a b) = Bytes.toByteList a ++ Bytes.toByteList b := by
  simp [appendLinear, toByteList_append]

@[simp] private theorem toByteList_emptyLinear :
    Bytes.toByteList (emptyLinear ()) = [] := by
  rfl

/-! ### Fast varint / fixed-width pushers -/

private def pushVarintAux : Bytes → Nat → Nat → Bytes
  | acc, 0, _ => acc
  | acc, fuel + 1, n =>
      if n < 128 then pushByteLinear acc (UInt8.ofNat n)
      else pushVarintAux (pushByteLinear acc (UInt8.ofNat (n % 128 + 128))) fuel (n / 128)

private def pushVarint (acc : Bytes) (n : Nat) : Bytes :=
  pushVarintAux acc (n + 1) n

private theorem toByteList_pushVarintAux (acc : Bytes) (fuel n : Nat) :
    Bytes.toByteList (pushVarintAux acc fuel n)
      = Bytes.toByteList acc ++ varintEncodeAux fuel n := by
  induction fuel generalizing acc n with
  | zero => simp [pushVarintAux, varintEncodeAux]
  | succ fuel ih =>
      rw [varintEncodeAux.eq_2]
      by_cases h : n < 128
      · rw [ite_eq_left h]
        simp [pushVarintAux, h]
      · rw [ite_eq_right h]
        simp only [pushVarintAux]
        rw [ite_eq_right (by omega : ¬ n < 128)]
        rw [ih (pushByteLinear acc (UInt8.ofNat (n % 128 + 128))) (n / 128)]
        simp [List.append_assoc]

private theorem toByteList_pushVarint (acc : Bytes) (n : Nat) :
    Bytes.toByteList (pushVarint acc n) = Bytes.toByteList acc ++ varintEncode n :=
  toByteList_pushVarintAux acc (n + 1) n

private def pushLeBytesAux : Bytes → Nat → Nat → Bytes
  | acc, 0, _ => acc
  | acc, k + 1, n =>
      pushLeBytesAux (pushByteLinear acc (UInt8.ofNat (n % 256))) k (n / 256)

private def pushLeBytes (acc : Bytes) (k n : Nat) : Bytes :=
  pushLeBytesAux acc k n

private theorem toByteList_pushLeBytesAux (acc : Bytes) (k n : Nat) :
    Bytes.toByteList (pushLeBytesAux acc k n) = Bytes.toByteList acc ++ leBytes k n := by
  induction k generalizing acc n with
  | zero => simp [pushLeBytesAux, leBytes]
  | succ k ih =>
      rw [leBytes.eq_2]
      simp only [pushLeBytesAux]
      rw [ih (pushByteLinear acc (UInt8.ofNat (n % 256))) (n / 256)]
      simp [List.append_assoc]

private theorem toByteList_pushLeBytes (acc : Bytes) (k n : Nat) :
    Bytes.toByteList (pushLeBytes acc k n) = Bytes.toByteList acc ++ leBytes k n :=
  toByteList_pushLeBytesAux acc k n


private theorem leBytes_length (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => simp [leBytes]
  | succ k ih =>
      rw [leBytes.eq_2]
      simp [ih (n / 256)]

private def varintLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 128 then 1 else varintLenAux fuel (n / 128) + 1

private def varintLen (n : Nat) : Nat := varintLenAux (n + 1) n

private theorem varintLenAux_eq (fuel n : Nat) :
    varintLenAux fuel n = (varintEncodeAux fuel n).length := by
  induction fuel generalizing n with
  | zero => simp [varintLenAux, varintEncodeAux]
  | succ fuel ih =>
      rw [varintEncodeAux.eq_2]
      by_cases h : n < 128
      · rw [ite_eq_left h]
        simp [varintLenAux, h]
      · rw [ite_eq_right h]
        simp [varintLenAux, h, ih]

private theorem varintLen_eq (n : Nat) :
    varintLen n = (varintEncode n).length :=
  varintLenAux_eq (n + 1) n

private def pushPayloadOf (st : ScalarTy) (v : SVal) (acc : Bytes) : Bytes :=
  match st.cls, v with
  | .varint, .n n => pushVarint acc n
  | .i32, .n n => pushLeBytes acc 4 n
  | .i64, .n n => pushLeBytes acc 8 n
  | .len, .s b => appendLinear (pushVarint acc b.size) b
  | _, _ => acc

private theorem toByteList_pushPayloadOf (st : ScalarTy) (v : SVal) (acc : Bytes) :
    Bytes.toByteList (pushPayloadOf st v acc)
      = Bytes.toByteList acc ++ payloadOf st v := by
  cases v with
  | n n =>
      cases st <;> simp [pushPayloadOf, payloadOf, ScalarTy.cls,
        toByteList_pushVarint, toByteList_pushLeBytes]
  | s b =>
      cases st <;> simp [pushPayloadOf, payloadOf, ScalarTy.cls,
        toByteList_pushVarint, toByteList_appendLinear, List.append_assoc]

private def pushPackedOf (st : ScalarTy) (v : SVal) (acc : Bytes) : Bytes :=
  match st.cls, v with
  | .varint, .n n => pushVarint acc n
  | .i32, .n n => pushLeBytes acc 4 n
  | .i64, .n n => pushLeBytes acc 8 n
  | _, _ => acc

private theorem toByteList_pushPackedOf (st : ScalarTy) (v : SVal) (acc : Bytes) :
    Bytes.toByteList (pushPackedOf st v acc)
      = Bytes.toByteList acc ++ packedOf st v := by
  cases v with
  | n n =>
      cases st <;> simp [pushPackedOf, packedOf, ScalarTy.cls,
        toByteList_pushVarint, toByteList_pushLeBytes]
  | s b =>
      cases st <;> simp [pushPackedOf, packedOf, ScalarTy.cls]

private def pushPackConcat (st : ScalarTy) (acc : Bytes) : List SVal → Bytes
  | [] => acc
  | v :: vs => pushPackConcat st (pushPackedOf st v acc) vs

private theorem toByteList_pushPackConcat (st : ScalarTy) (acc : Bytes) (vs : List SVal) :
    Bytes.toByteList (pushPackConcat st acc vs)
      = Bytes.toByteList acc ++ packConcat st vs := by
  induction vs generalizing acc with
  | nil => simp [pushPackConcat, packConcat]
  | cons v vs ih =>
      simp only [pushPackConcat, packConcat]
      rw [ih (pushPackedOf st v acc), toByteList_pushPackedOf, List.append_assoc]

private def packedLenOf (st : ScalarTy) (v : SVal) : Nat :=
  match st.cls, v with
  | .varint, .n n => varintLen n
  | .i32, .n _ => 4
  | .i64, .n _ => 8
  | _, _ => 0

private theorem packedLenOf_eq (st : ScalarTy) (v : SVal) :
    packedLenOf st v = (packedOf st v).length := by
  cases v with
  | n n =>
      cases st <;> simp [packedLenOf, packedOf, ScalarTy.cls,
        varintLen_eq, leBytes_length]
  | s b =>
      cases st <;> simp [packedLenOf, packedOf, ScalarTy.cls]

private def packedLength (st : ScalarTy) : List SVal → Nat
  | [] => 0
  | v :: vs => packedLenOf st v + packedLength st vs

private theorem packedLength_eq (st : ScalarTy) (vs : List SVal) :
    packedLength st vs = (packConcat st vs).length := by
  induction vs with
  | nil => simp [packedLength, packConcat]
  | cons v vs ih =>
      simp [packedLength, packConcat, packedLenOf_eq, ih]

private def pushKey (acc : Bytes) (num : Nat) (wt : WireType) : Bytes :=
  pushVarint acc (num * 8 + wt.code)

private theorem toByteList_pushKey (acc : Bytes) (num : Nat) (wt : WireType) :
    Bytes.toByteList (pushKey acc num wt)
      = Bytes.toByteList acc ++ keyBytes num wt := by
  simp [pushKey, keyBytes, toByteList_pushVarint]


mutual
private def encodeMsgAcc (s : Schema) (acc : Bytes) : Msg → Bytes
  | [] => acc
  | (num, v) :: rest =>
      let acc' := match findField s num with
        | some ty => pushFieldAcc num ty v acc
        | none => acc
      encodeMsgAcc s acc' rest

private def pushFieldAcc (num : Nat) : (ty : FieldTy) → Val → Bytes → Bytes
  | .scalar st, .scalar sv, acc =>
      pushPayloadOf st sv (pushKey acc num st.wire)
  | .optional st, .scalar sv, acc =>
      pushPayloadOf st sv (pushKey acc num st.wire)
  | .message s, .message m, acc =>
      let child := encodeMsgAcc s (emptyLinear ()) m
      appendLinear (pushVarint (pushKey acc num .len) child.size) child
  | .oneof _ (.scalar st), .scalar sv, acc =>
      pushPayloadOf st sv (pushKey acc num st.wire)
  | .oneof _ (.message s), .message m, acc =>
      let child := encodeMsgAcc s (emptyLinear ()) m
      appendLinear (pushVarint (pushKey acc num .len) child.size) child
  | .repeated (.scalar st), .repeated vs, acc =>
      if st.packable then
        let acc1 := pushKey acc num .len
        let acc2 := pushVarint acc1 (packedLength st vs)
        pushPackConcat st acc2 vs
      else acc
  | .repeated t, v, acc =>
      pushElemAcc t v (pushKey acc num .len)
  | _, _, acc => acc

private def pushElemAcc : (t : ElemTy) → Val → Bytes → Bytes
  | .scalar st, .scalar sv, acc => pushPayloadOf st sv acc
  | .message s, .message m, acc =>
      let child := encodeMsgAcc s (emptyLinear ()) m
      appendLinear (pushVarint acc child.size) child
  | _, _, acc => acc
end

private def encodeMsgRawFast (s : Schema) (m : Msg) : Bytes :=
  encodeMsgAcc s (emptyLinear ()) m

private theorem encodeMsgAcc_eq (s : Schema) (m : Msg) (acc : Bytes) :
    Bytes.toByteList (encodeMsgAcc s acc m)
      = Bytes.toByteList acc ++ encodeMsgRaw s m := by
  exact encodeMsgRaw.induct
    (motive1 := fun s m =>
      ∀ acc, Bytes.toByteList (encodeMsgAcc s acc m)
        = Bytes.toByteList acc ++ encodeMsgRaw s m)
    (motive2 := fun num ty v =>
      ∀ acc, Bytes.toByteList (pushFieldAcc num ty v acc)
        = Bytes.toByteList acc ++ encodeField num ty v)
    (motive3 := fun t v =>
      ∀ acc, Bytes.toByteList (pushElemAcc t v acc)
        = Bytes.toByteList acc ++ elemPayload t v)
    (by
      intro s acc
      simp [encodeMsgAcc, encodeMsgRaw])
    (by
      intro s num v rest ihField ihRest acc
      simp only [encodeMsgAcc, encodeMsgRaw]
      cases hfind : findField s num with
      | none =>
          rw [ihRest acc]
          simp
      | some ty =>
          rw [ihRest (pushFieldAcc num ty v acc), ihField ty acc]
          simp [List.append_assoc])
    (by
      intro num st sv acc
      simp [pushFieldAcc, encodeField, toByteList_pushPayloadOf,
        toByteList_pushKey, List.append_assoc])
    (by
      intro num st sv acc
      simp [pushFieldAcc, encodeField, toByteList_pushPayloadOf,
        toByteList_pushKey, List.append_assoc])
    (by
      intro num s m ih acc
      have hchild : Bytes.toByteList (encodeMsgAcc s (emptyLinear ()) m)
          = encodeMsgRaw s m := by
        simpa [toByteList_emptyLinear] using ih (emptyLinear ())
      have hsize : (encodeMsgAcc s (emptyLinear ()) m).size
          = (encodeMsgRaw s m).length := by
        rw [← toByteList_length (encodeMsgAcc s (emptyLinear ()) m), hchild]
      simp only [pushFieldAcc, encodeField]
      rw [toByteList_appendLinear, toByteList_pushVarint, toByteList_pushKey, hchild, hsize]
      simp [List.append_assoc])
    (by
      intro num group st sv acc
      simp [pushFieldAcc, encodeField, toByteList_pushPayloadOf,
        toByteList_pushKey, List.append_assoc])
    (by
      intro num group s m ih acc
      have hchild : Bytes.toByteList (encodeMsgAcc s (emptyLinear ()) m)
          = encodeMsgRaw s m := by
        simpa [toByteList_emptyLinear] using ih (emptyLinear ())
      have hsize : (encodeMsgAcc s (emptyLinear ()) m).size
          = (encodeMsgRaw s m).length := by
        rw [← toByteList_length (encodeMsgAcc s (emptyLinear ()) m), hchild]
      simp only [pushFieldAcc, encodeField]
      rw [toByteList_appendLinear, toByteList_pushVarint, toByteList_pushKey, hchild, hsize]
      simp [List.append_assoc])
    (by
      intro num st vs hpk acc
      rw [encodeField.eq_6, ite_eq_left hpk]
      simp only [pushFieldAcc, hpk, ↓reduceIte]
      rw [toByteList_pushPackConcat, toByteList_pushVarint, toByteList_pushKey,
        packedLength_eq]
      simp [List.append_assoc])
    (by
      intro num st vs hpk acc
      rw [encodeField.eq_6, ite_eq_right hpk]
      simp [pushFieldAcc, hpk])
    (by
      intro num t v hnot ih acc
      rw [encodeField.eq_7 _ _ _ hnot]
      simp only [pushFieldAcc]
      rw [ih (pushKey acc num .len), toByteList_pushKey]
      simp [List.append_assoc])
    (by
      intro num ty x h1 h2 h3 h4 h5 h6 h7 acc
      cases ty <;> cases x <;> simp_all [pushFieldAcc, encodeField])
    (by
      intro st sv acc
      simp [pushElemAcc, elemPayload, toByteList_pushPayloadOf])
    (by
      intro s m ih acc
      have hchild : Bytes.toByteList (encodeMsgAcc s (emptyLinear ()) m)
          = encodeMsgRaw s m := by
        simpa [toByteList_emptyLinear] using ih (emptyLinear ())
      have hsize : (encodeMsgAcc s (emptyLinear ()) m).size
          = (encodeMsgRaw s m).length := by
        rw [← toByteList_length (encodeMsgAcc s (emptyLinear ()) m), hchild]
      simp only [pushElemAcc, elemPayload]
      rw [toByteList_appendLinear, toByteList_pushVarint, hchild, hsize]
      simp [List.append_assoc])
    (by
      intro t x h1 h2 acc
      cases t <;> cases x <;> simp_all [pushElemAcc, elemPayload])
    s m acc

def encodeMsgFast (s : CanonicalSchema) (m : Msg) : Bytes :=
  encodeMsgRawFast s.fields m

private theorem encodeMsgFast_eq (s : CanonicalSchema) (m : Msg) :
    encodeMsgFast s m = encodeMsg s m := by
  have hview := encodeMsgAcc_eq s.fields m (emptyLinear ())
  have hlist : Bytes.toByteList (encodeMsgRawFast s.fields m)
      = encodeMsgRaw s.fields m := by
    simpa [encodeMsgRawFast, toByteList_emptyLinear] using hview
  show encodeMsgRawFast s.fields m = (encodeMsgRaw s.fields m).toBytes
  rw [← toByteList_toBytes (encodeMsgRawFast s.fields m), hlist]

@[csimp] theorem encodeMsg_eq_fast : @encodeMsg = @encodeMsgFast := by
  funext s m
  exact (encodeMsgFast_eq s m).symm


/-! ### ByteArray slices for the fast decoder -/

private def sliceList (b : Bytes) (pos stop : Nat) : ByteList :=
  (Bytes.toByteList b).extract pos stop

private theorem toByteList_extract (b : Bytes) (pos stop : Nat) :
    Bytes.toByteList (b.extract pos stop) = sliceList b pos stop := by
  simp [Bytes.toByteList, sliceList, ByteArray.data_extract]

private theorem toByteList_getElem (b : Bytes) {i : Nat} (h : i < b.size) :
    (Bytes.toByteList b)[i]'(by rw [toByteList_length]; exact h) = b[i] := by
  simp [Bytes.toByteList, ByteArray.getElem_eq_getElem_data]

private theorem sliceList_nil_of_le {b : Bytes} {pos stop : Nat} (h : stop ≤ pos) :
    sliceList b pos stop = [] := by
  simp [sliceList, List.extract_eq_take_drop, Nat.sub_eq_zero_of_le h]

private theorem get!_eq_get (b : Bytes) {i : Nat} (h : i < b.size) :
    b.get! i = b[i] := by
  simp [ByteArray.get!, ByteArray.getElem_eq_getElem_data, h]

private theorem sliceList_cons {b : Bytes} {pos stop : Nat}
    (hpos : pos < stop) (hstop : stop ≤ b.size) :
    sliceList b pos stop = b.get! pos :: sliceList b (pos + 1) stop := by
  have hlen : pos < (Bytes.toByteList b).length := by
    rw [toByteList_length]; omega
  simp only [sliceList, List.extract_eq_take_drop]
  rw [List.drop_eq_getElem_cons hlen]
  have hsub : stop - pos = (stop - (pos + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]
  congr 1
  exact (toByteList_getElem b (i := pos) (by omega)).trans
    (get!_eq_get b (by omega)).symm

private theorem sliceList_length {b : Bytes} {pos stop : Nat}
    (hp : pos ≤ stop) (hs : stop ≤ b.size) :
    (sliceList b pos stop).length = stop - pos := by
  simp [sliceList, List.extract_eq_take_drop, List.length_take, List.length_drop,
    toByteList_length]
  omega

private theorem sliceList_split {b : Bytes} {pos mid stop : Nat}
    (hp : pos ≤ mid) (hm : mid ≤ stop) :
    sliceList b pos stop = sliceList b pos mid ++ sliceList b mid stop := by
  have hsub : stop - pos = (mid - pos) + (stop - mid) := by omega
  simp only [sliceList, List.extract_eq_take_drop]
  rw [hsub, List.take_add]
  have hdrop : ((Bytes.toByteList b).drop pos).drop (mid - pos)
      = (Bytes.toByteList b).drop mid := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]


/-! ### Fast varint reader/decoder on a byte range -/

private def varintReadFastAux (b : Bytes) (stop : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, pos, shift, acc =>
      if pos < stop then
        let x := b.get! pos
        if x.toNat < 128 then
          some (acc + x.toNat * 2 ^ shift, pos + 1)
        else
          varintReadFastAux b stop fuel (pos + 1) (shift + 7)
            (acc + (x.toNat % 128) * 2 ^ shift)
      else none

private def varintReadFast (b : Bytes) (stop : Nat)
    (shift acc pos : Nat) : Option (Nat × Nat) :=
  varintReadFastAux b stop (stop - pos) pos shift acc

private theorem varintReadFastAux_spec (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) :
    ∀ fuel pos shift acc, stop - pos ≤ fuel →
      Option.map (fun p : Nat × Nat => (p.1, sliceList b p.2 stop))
          (varintReadFastAux b stop fuel pos shift acc)
        = varintRead shift acc (sliceList b pos stop) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos shift acc hfuel
      have hnil : sliceList b pos stop = [] := by
        apply sliceList_nil_of_le; omega
      simp [varintReadFastAux, varintRead, hnil]
  | succ fuel ih =>
      intro pos shift acc hfuel
      by_cases hpos : pos < stop
      · have hcons := sliceList_cons (b := b) hpos hstop
        rw [varintReadFastAux.eq_2]
        simp only [ite_eq_left hpos]
        rw [hcons]
        simp only [varintRead.eq_2]
        by_cases hsmall : (b.get! pos).toNat < 128
        · simp only [hsmall, ↓reduceIte, Option.map]
        · simp only [hsmall, ↓reduceIte, Option.map]
          have hrec := ih (pos + 1) (shift + 7)
            (acc + ((b.get! pos).toNat % 128) * 2 ^ shift) (by omega)
          simpa [Option.map, Prod.mk.injEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hrec
      · have hnil : sliceList b pos stop = [] := by
          apply sliceList_nil_of_le; omega
        rw [varintReadFastAux.eq_2]
        simp [hpos, hnil, varintRead]


private def varintPrefixFastAux (b : Bytes) (stop : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, pos, n =>
      if pos < stop then
        let x := b.get! pos
        if n < 128 then x == UInt8.ofNat n
        else
          x == UInt8.ofNat (n % 128 + 128) &&
            varintPrefixFastAux b stop fuel (pos + 1) (n / 128)
      else false

private def varintPrefixFast (b : Bytes) (stop : Nat)
    (pos n : Nat) : Bool :=
  varintPrefixFastAux b stop (n + 1) pos n

private theorem varintPrefixFastAux_spec (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) :
    ∀ fuel pos n,
      varintPrefixFastAux b stop fuel pos n
        = varintPrefixAux fuel n (sliceList b pos stop) := by
  intro fuel
  induction fuel with
  | zero => intro pos n; simp [varintPrefixFastAux, varintPrefixAux]
  | succ fuel ih =>
      intro pos n
      by_cases hpos : pos < stop
      · have hcons := sliceList_cons (b := b) hpos hstop
        rw [varintPrefixFastAux.eq_2, hcons]
        simp only [ite_eq_left hpos, varintPrefixAux]
        by_cases hsmall : n < 128
        · simp only [hsmall, ↓reduceIte]
        · simp only [hsmall, ↓reduceIte, ih (pos + 1) (n / 128)]
      · have hnil : sliceList b pos stop = [] := by
          apply sliceList_nil_of_le; omega
        rw [varintPrefixFastAux.eq_2, hnil]
        simp [hpos, varintPrefixAux]

private def varintDecodeFast (b : Bytes) (stop : Nat)
    (pos : Nat) : Option (Nat × Nat) :=
  match varintReadFast b stop 0 0 pos with
  | some (v, pos') =>
      if varintPrefixFast b stop pos v then some (v, pos') else none
  | none => none

private theorem varintDecodeFast_spec (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) (pos : Nat) :
    Option.map (fun p : Nat × Nat => (p.1, sliceList b p.2 stop))
        (varintDecodeFast b stop pos)
      = varintDecode (sliceList b pos stop) := by
  have hread := varintReadFastAux_spec b hstop (stop - pos) pos 0 0 (Nat.le_refl _)
  simp only [varintDecodeFast, varintReadFast, varintDecode]
  cases hf : varintReadFastAux b stop (stop - pos) pos 0 0 with
  | none =>
      rw [hf] at hread
      simp only [Option.map] at hread
      rw [← hread]
      simp
  | some p =>
      obtain ⟨v, pos'⟩ := p
      rw [hf] at hread
      simp only [Option.map] at hread
      rw [← hread]
      simp only [varintPrefixFast, varintPrefixFastAux_spec b hstop (v + 1) pos v]
      by_cases hc : varintPrefixAux (v + 1) v (sliceList b pos stop) = true <;>
        simp [hc]

private theorem varintReadFastAux_bounds (b : Bytes) {stop : Nat}
    (_hstop : stop ≤ b.size) :
    ∀ fuel pos shift acc v pos',
      varintReadFastAux b stop fuel pos shift acc = some (v, pos') →
        pos ≤ pos' ∧ pos' ≤ stop := by
  intro fuel
  induction fuel with
  | zero => intro pos shift acc v pos' h; simp [varintReadFastAux] at h
  | succ fuel ih =>
      intro pos shift acc v pos' h
      rw [varintReadFastAux.eq_2] at h
      by_cases hpos : pos < stop
      · simp only [ite_eq_left hpos] at h
        by_cases hsmall : (b.get! pos).toNat < 128
        · simp only [hsmall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          omega
        · simp only [hsmall, ↓reduceIte] at h
          have hb := ih (pos + 1) (shift + 7) _ v pos' h
          omega
      · simp [hpos] at h

private theorem varintReadFastAux_pos_gt (b : Bytes) {stop : Nat}
    (_hstop : stop ≤ b.size) :
    ∀ fuel pos shift acc v pos',
      varintReadFastAux b stop fuel pos shift acc = some (v, pos') →
        pos < pos' := by
  intro fuel
  induction fuel with
  | zero => intro pos shift acc v pos' h; simp [varintReadFastAux] at h
  | succ fuel ih =>
      intro pos shift acc v pos' h
      rw [varintReadFastAux.eq_2] at h
      by_cases hpos : pos < stop
      · simp only [ite_eq_left hpos] at h
        by_cases hsmall : (b.get! pos).toNat < 128
        · simp only [hsmall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          omega
        · simp only [hsmall, ↓reduceIte] at h
          have hb := ih (pos + 1) (shift + 7) _ v pos' h
          omega
      · simp [hpos] at h

private theorem varintDecodeFast_bounds (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) {pos v pos' : Nat}
    (h : varintDecodeFast b stop pos = some (v, pos')) :
    pos ≤ pos' ∧ pos' ≤ stop := by
  unfold varintDecodeFast at h
  cases hread : varintReadFast b stop 0 0 pos with
  | none => rw [hread] at h; simp at h
  | some p =>
      obtain ⟨v', pos''⟩ := p
      rw [hread] at h
      simp only at h
      by_cases hc : varintPrefixFast b stop pos v' = true
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change varintReadFastAux b stop (stop - pos) pos 0 0 = some (v', pos'') at hread
        exact varintReadFastAux_bounds b hstop (stop - pos) pos 0 0 v' pos'' hread
      · rw [ite_eq_right hc] at h
        simp at h


private theorem varintDecodeFast_pos_gt (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) {pos v pos' : Nat}
    (h : varintDecodeFast b stop pos = some (v, pos')) :
    pos < pos' := by
  unfold varintDecodeFast at h
  cases hread : varintReadFast b stop 0 0 pos with
  | none => rw [hread] at h; simp at h
  | some p =>
      obtain ⟨v', pos''⟩ := p
      rw [hread] at h
      simp only at h
      by_cases hc : varintPrefixFast b stop pos v' = true
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change varintReadFastAux b stop (stop - pos) pos 0 0 = some (v', pos'') at hread
        exact varintReadFastAux_pos_gt b hstop (stop - pos) pos 0 0 v' pos'' hread
      · rw [ite_eq_right hc] at h
        simp at h

private def leReadFast (b : Bytes) (stop : Nat) :
    Nat → Nat → Option (Nat × Nat)
  | 0, pos => some (0, pos)
  | k + 1, pos =>
      if pos < stop then
        let x := b.get! pos
        match leReadFast b stop k (pos + 1) with
        | none => none
        | some (v, pos') => some (x.toNat + 256 * v, pos')
      else none

private theorem leReadFast_spec (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) :
    ∀ k pos,
      Option.map (fun p : Nat × Nat => (p.1, sliceList b p.2 stop))
          (leReadFast b stop k pos)
        = leRead k (sliceList b pos stop) := by
  intro k
  induction k with
  | zero => intro pos; simp [leReadFast, leRead]
  | succ k ih =>
      intro pos
      by_cases hpos : pos < stop
      · have hcons := sliceList_cons (b := b) hpos hstop
        rw [leReadFast.eq_2, hcons]
        simp only [ite_eq_left hpos, leRead]
        have hih := ih (pos + 1)
        cases hrec : leReadFast b stop k (pos + 1) with
        | none =>
            rw [hrec] at hih
            simp only [Option.map] at hih
            rw [← hih]
            simp
        | some p =>
            obtain ⟨v, pos'⟩ := p
            rw [hrec] at hih
            simp only [Option.map] at hih
            rw [← hih]
            simp [Option.map]
      · have hnil : sliceList b pos stop = [] := by
          apply sliceList_nil_of_le; omega
        rw [leReadFast.eq_2, hnil]
        simp [hpos, leRead]

private theorem leReadFast_spec_pos (b : Bytes) {stop : Nat}
    (_hstop : stop ≤ b.size) :
    ∀ k pos v pos', pos ≤ stop →
      leReadFast b stop k pos = some (v, pos') →
        pos' = pos + k ∧ pos + k ≤ stop := by
  intro k
  induction k with
  | zero =>
      intro pos v pos' hp h
      simp only [leReadFast, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      omega
  | succ k ih =>
      intro pos v pos' hp h
      rw [leReadFast.eq_2] at h
      by_cases hpos : pos < stop
      · simp only [ite_eq_left hpos] at h
        cases hrec : leReadFast b stop k (pos + 1) with
        | none => rw [hrec] at h; simp at h
        | some p =>
            obtain ⟨v', pos''⟩ := p
            rw [hrec] at h
            simp only at h
            have hin := ih (pos + 1) v' pos'' (by omega) hrec
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            constructor <;> omega
      · simp [hpos] at h


/-! ### Fast scalar payloads and length prefixes -/

private def parseScalarPayloadFast (st : ScalarTy) (b : Bytes) (stop : Nat)
    (pos : Nat) : Option (SVal × Nat) :=
  match st.cls with
  | .varint =>
      match varintDecodeFast b stop pos with
      | some (v, pos') => some (.n v, pos')
      | none => none
  | .i32 =>
      match leReadFast b stop 4 pos with
      | some (v, pos') => some (.n v, pos')
      | none => none
  | .i64 =>
      match leReadFast b stop 8 pos with
      | some (v, pos') => some (.n v, pos')
      | none => none
  | .len =>
      match varintDecodeFast b stop pos with
      | none => none
      | some (n, pos1) =>
          if pos1 + n ≤ stop then
            some (.s (b.extract pos1 (pos1 + n)), pos1 + n)
          else none

private theorem extract_eq_slice_toBytes (b : Bytes) {pos stop : Nat}
    (_h : pos ≤ stop) (_hs : stop ≤ b.size) :
    b.extract pos stop = (sliceList b pos stop).toBytes := by
  apply ByteArray.ext
  rw [← toByteList_toBytes (b.extract pos stop), toByteList_extract]

private theorem parseScalarPayloadFast_spec (st : ScalarTy) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) (pos : Nat) :
    Option.map (fun p : SVal × Nat => (p.1, sliceList b p.2 stop))
        (parseScalarPayloadFast st b stop pos)
      = parseScalarPayload st (sliceList b pos stop) := by
  cases hc : st.cls with
  | varint =>
      simp only [parseScalarPayloadFast, parseScalarPayload, hc]
      cases hd : varintDecodeFast b stop pos with
      | none =>
          have hspec := varintDecodeFast_spec b hstop pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp
      | some p =>
          obtain ⟨v, pos'⟩ := p
          have hspec := varintDecodeFast_spec b hstop pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp [Option.map]
  | i32 =>
      simp only [parseScalarPayloadFast, parseScalarPayload, hc]
      cases hd : leReadFast b stop 4 pos with
      | none =>
          have hspec := leReadFast_spec b hstop 4 pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp
      | some p =>
          obtain ⟨v, pos'⟩ := p
          have hspec := leReadFast_spec b hstop 4 pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp [Option.map]
  | i64 =>
      simp only [parseScalarPayloadFast, parseScalarPayload, hc]
      cases hd : leReadFast b stop 8 pos with
      | none =>
          have hspec := leReadFast_spec b hstop 8 pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp
      | some p =>
          obtain ⟨v, pos'⟩ := p
          have hspec := leReadFast_spec b hstop 8 pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp [Option.map]
  | len =>
      simp only [parseScalarPayloadFast, parseScalarPayload, hc]
      cases hd : varintDecodeFast b stop pos with
      | none =>
          have hspec := varintDecodeFast_spec b hstop pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          simp
      | some p =>
          obtain ⟨n, pos1⟩ := p
          have hspec := varintDecodeFast_spec b hstop pos
          rw [hd] at hspec
          simp only [Option.map] at hspec
          rw [← hspec]
          have hb := varintDecodeFast_bounds b hstop hd
          have hpos1 : pos1 ≤ stop := hb.2
          by_cases hle : pos1 + n ≤ stop
          · have hsplit : split n (sliceList b pos1 stop)
                = some (sliceList b pos1 (pos1 + n), sliceList b (pos1 + n) stop) := by
              have hlen0 := sliceList_length (b := b) (pos := pos1) (stop := pos1 + n)
                (by omega) (by omega)
              have hlen : (sliceList b pos1 (pos1 + n)).length = n := by omega
              have hcat := sliceList_split (b := b) (pos := pos1) (mid := pos1 + n)
                (stop := stop) (by omega) hle
              have hspl : split (sliceList b pos1 (pos1 + n)).length
                    (sliceList b pos1 stop)
                  = some (sliceList b pos1 (pos1 + n), sliceList b (pos1 + n) stop) := by
                rw [hcat]
                exact split_of_length _ _
              rwa [hlen] at hspl
            have hext := extract_eq_slice_toBytes b (pos := pos1) (stop := pos1 + n)
              (by omega) (by omega)
            simp only [hle, ↓reduceIte, Option.map, hsplit, hext]
          · have hneq : ¬ n ≤ (sliceList b pos1 stop).length := by
              rw [sliceList_length hpos1 hstop]
              omega
            have hsplit : split n (sliceList b pos1 stop) = none := by
              have hmin : min n (sliceList b pos1 stop).length ≠ n := by
                intro hm
                have hle' : n ≤ (sliceList b pos1 stop).length := by
                  rw [← hm]
                  exact Nat.min_le_right _ _
                exact hneq hle'
              simp [split, List.splitAt_eq, List.length_take, hmin]
            simp only [hle, ↓reduceIte, Option.map, hsplit]

private def parseLenFast (b : Bytes) (stop : Nat)
    (pos : Nat) : Option (Nat × Nat) :=
  match varintDecodeFast b stop pos with
  | none => none
  | some (n, pos1) =>
      if pos1 + n ≤ stop then some (pos1, pos1 + n) else none

private theorem parseLenFast_spec (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) (pos : Nat) :
    Option.map (fun q : Nat × Nat => (sliceList b q.1 q.2, sliceList b q.2 stop))
        (parseLenFast b stop pos)
      = parseLen (sliceList b pos stop) := by
  unfold parseLenFast parseLen
  cases hd : varintDecodeFast b stop pos with
  | none =>
      have hspec := varintDecodeFast_spec b hstop pos
      rw [hd] at hspec
      simp only [Option.map] at hspec
      rw [← hspec]
      simp
  | some p =>
      obtain ⟨n, pos1⟩ := p
      have hspec := varintDecodeFast_spec b hstop pos
      rw [hd] at hspec
      simp only [Option.map] at hspec
      rw [← hspec]
      have hb := varintDecodeFast_bounds b hstop hd
      have hpos1 : pos1 ≤ stop := hb.2
      by_cases hle : pos1 + n ≤ stop
      · have hsplit : split n (sliceList b pos1 stop)
            = some (sliceList b pos1 (pos1 + n), sliceList b (pos1 + n) stop) := by
          have hlen0 := sliceList_length (b := b) (pos := pos1) (stop := pos1 + n)
            (by omega) (by omega)
          have hlen : (sliceList b pos1 (pos1 + n)).length = n := by omega
          have hcat := sliceList_split (b := b) (pos := pos1) (mid := pos1 + n)
            (stop := stop) (by omega) hle
          have hspl : split (sliceList b pos1 (pos1 + n)).length
                (sliceList b pos1 stop)
              = some (sliceList b pos1 (pos1 + n), sliceList b (pos1 + n) stop) := by
            rw [hcat]
            exact split_of_length _ _
          rwa [hlen] at hspl
        simp only [hle, ↓reduceIte, Option.map, hsplit]
      · have hneq : ¬ n ≤ (sliceList b pos1 stop).length := by
          rw [sliceList_length hpos1 hstop]
          omega
        have hsplit : split n (sliceList b pos1 stop) = none := by
          have hmin : min n (sliceList b pos1 stop).length ≠ n := by
            intro hm
            have hle' : n ≤ (sliceList b pos1 stop).length := by
              rw [← hm]
              exact Nat.min_le_right _ _
            exact hneq hle'
          simp [split, List.splitAt_eq, List.length_take, hmin]
        simp only [hle, ↓reduceIte, Option.map, hsplit]

private theorem parseLenFast_bounds (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) {pos cs ce : Nat}
    (h : parseLenFast b stop pos = some (cs, ce)) :
    pos < cs ∧ cs ≤ ce ∧ ce ≤ stop := by
  unfold parseLenFast at h
  cases hd : varintDecodeFast b stop pos with
  | none => rw [hd] at h; simp at h
  | some p =>
      obtain ⟨n, pos1⟩ := p
      rw [hd] at h
      simp only at h
      by_cases hle : pos1 + n ≤ stop
      · rw [ite_eq_left hle] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hgt := varintDecodeFast_pos_gt b hstop hd
        omega
      · rw [ite_eq_right hle] at h
        simp at h


private theorem parseScalarPayloadFast_bounds (st : ScalarTy) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) {pos pos' : Nat} {sv : SVal}
    (h : parseScalarPayloadFast st b stop pos = some (sv, pos')) :
    pos ≤ pos' ∧ pos' ≤ stop := by
  cases hc : st.cls with
  | varint =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : varintDecodeFast b stop pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact varintDecodeFast_bounds b hstop hd
  | i32 =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : leReadFast b stop 4 pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hpos : pos < stop := by
            rw [leReadFast.eq_2] at hd
            by_cases hp : pos < stop
            · exact hp
            · simp [hp] at hd
          have hin := leReadFast_spec_pos b hstop 4 pos v p' (by omega) hd
          omega
  | i64 =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : leReadFast b stop 8 pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hpos : pos < stop := by
            rw [leReadFast.eq_2] at hd
            by_cases hp : pos < stop
            · exact hp
            · simp [hp] at hd
          have hin := leReadFast_spec_pos b hstop 8 pos v p' (by omega) hd
          omega
  | len =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : varintDecodeFast b stop pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨n, pos1⟩ := p
          rw [hd] at h
          simp only at h
          by_cases hle : pos1 + n ≤ stop
          · rw [ite_eq_left hle] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have hb := varintDecodeFast_bounds b hstop hd
            omega
          · rw [ite_eq_right hle] at h
            simp at h

private theorem parseScalarPayloadFast_pos_gt (st : ScalarTy) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) {pos pos' : Nat} {sv : SVal}
    (h : parseScalarPayloadFast st b stop pos = some (sv, pos')) :
    pos < pos' := by
  have hb := parseScalarPayloadFast_bounds st b hstop h
  cases hc : st.cls with
  | varint =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : varintDecodeFast b stop pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact varintDecodeFast_pos_gt b hstop hd
  | i32 =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : leReadFast b stop 4 pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hpos : pos < stop := by
            rw [leReadFast.eq_2] at hd
            by_cases hp : pos < stop
            · exact hp
            · simp [hp] at hd
          have hin := leReadFast_spec_pos b hstop 4 pos v p' (by omega) hd
          omega
  | i64 =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : leReadFast b stop 8 pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨v, p'⟩ := p
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hpos : pos < stop := by
            rw [leReadFast.eq_2] at hd
            by_cases hp : pos < stop
            · exact hp
            · simp [hp] at hd
          have hin := leReadFast_spec_pos b hstop 8 pos v p' (by omega) hd
          omega
  | len =>
      simp only [parseScalarPayloadFast, hc] at h
      cases hd : varintDecodeFast b stop pos with
      | none => rw [hd] at h; simp at h
      | some p =>
          obtain ⟨n, pos1⟩ := p
          rw [hd] at h
          simp only at h
          by_cases hle : pos1 + n ≤ stop
          · rw [ite_eq_left hle] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have hgt := varintDecodeFast_pos_gt b hstop hd
            omega
          · rw [ite_eq_right hle] at h
            simp at h


private def unpackAuxFast (st : ScalarTy) (b : Bytes) (stop : Nat) :
    Nat → Nat → Option (List SVal × Nat)
  | 0, pos =>
      if pos < stop then none else some ([], pos)
  | fuel + 1, pos =>
      if pos < stop then
        match parseScalarPayloadFast st b stop pos with
        | none => none
        | some (sv, pos') =>
            match unpackAuxFast st b stop fuel pos' with
            | none => none
            | some (vs, pos'') => some (sv :: vs, pos'')
      else some ([], pos)

private theorem unpackAuxFast_spec (st : ScalarTy) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) :
    ∀ fuel pos, stop - pos ≤ fuel →
      Option.map (fun p : List SVal × Nat => (p.1, sliceList b p.2 stop))
          (unpackAuxFast st b stop fuel pos)
        = unpackAux st (sliceList b pos stop) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos hfuel
      by_cases hpos : pos < stop
      · omega
      · have hnil : sliceList b pos stop = [] := by
          apply sliceList_nil_of_le; omega
        rw [unpackAuxFast.eq_1, hnil, unpackAux.eq_1]
        simp [hpos, hnil]
  | succ fuel ih =>
      intro pos hfuel
      by_cases hpos : pos < stop
      · have hcons := sliceList_cons (b := b) hpos hstop
        rw [unpackAuxFast.eq_2, hcons, unpackAux.eq_2]
        simp only [ite_eq_left hpos]
        cases hparse : parseScalarPayloadFast st b stop pos with
        | none =>
            have hspec := parseScalarPayloadFast_spec st b hstop pos
            rw [hparse] at hspec
            simp only [Option.map] at hspec
            rw [hcons] at hspec
            rw [← hspec]
            simp
        | some p =>
            obtain ⟨sv, pos'⟩ := p
            have hspec := parseScalarPayloadFast_spec st b hstop pos
            rw [hparse] at hspec
            simp only [Option.map] at hspec
            rw [hcons] at hspec
            have hbound := parseScalarPayloadFast_bounds st b hstop hparse
            have hgt := parseScalarPayloadFast_pos_gt st b hstop hparse
            have hinv : stop - pos' ≤ fuel := by omega
            have hih := ih pos' hinv
            rw [← hspec]
            simp only [Option.map]
            cases hrec : unpackAuxFast st b stop fuel pos' with
            | none =>
                rw [hrec] at hih
                simp only [Option.map] at hih
                rw [← hih]
            | some q =>
                obtain ⟨vs, pos''⟩ := q
                rw [hrec] at hih
                simp only [Option.map] at hih
                rw [← hih]
      · have hnil : sliceList b pos stop = [] := by
          apply sliceList_nil_of_le; omega
        rw [unpackAuxFast.eq_2, hnil, unpackAux.eq_1]
        simp [hpos, hnil]

private theorem unpackAuxFast_bounds (st : ScalarTy) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) :
    ∀ fuel pos, pos ≤ stop →
      ∀ vs pos', unpackAuxFast st b stop fuel pos = some (vs, pos') →
        pos ≤ pos' ∧ pos' ≤ stop := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos hp vs pos' h
      rw [unpackAuxFast.eq_1] at h
      by_cases hpos : pos < stop
      · simp [hpos] at h
      · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega
  | succ fuel ih =>
      intro pos hp vs pos' h
      rw [unpackAuxFast.eq_2] at h
      by_cases hpos : pos < stop
      · simp only [ite_eq_left hpos] at h
        cases hparse : parseScalarPayloadFast st b stop pos with
        | none => rw [hparse] at h; simp at h
        | some p =>
            obtain ⟨sv, p1⟩ := p
            rw [hparse] at h
            simp only at h
            have hb := parseScalarPayloadFast_bounds st b hstop hparse
            cases hrec : unpackAuxFast st b stop fuel p1 with
            | none => rw [hrec] at h; simp at h
            | some q =>
                obtain ⟨vs', p2⟩ := q
                rw [hrec] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hbi := ih p1 hb.2 vs' p2 hrec
                omega
      · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega

private def unpackFast (st : ScalarTy) (b : Bytes) (stop : Nat)
    (start : Nat) : Option (List SVal) :=
  match unpackAuxFast st b stop (stop - start) start with
  | none => none
  | some p => if p.2 = stop then some p.1 else none

private theorem unpackFast_spec (st : ScalarTy) (b : Bytes) {stop : Nat}
    (hstop : stop ≤ b.size) {start : Nat} (hp : start ≤ stop) :
    unpackFast st b stop start = unpack st (sliceList b start stop) := by
  unfold unpackFast unpack
  have hspec := unpackAuxFast_spec st b hstop (stop - start) start (Nat.le_refl _)
  cases hrec : unpackAuxFast st b stop (stop - start) start with
  | none =>
      rw [hrec] at hspec
      simp only [Option.map] at hspec
      rw [← hspec]
  | some p =>
      obtain ⟨vs, pos'⟩ := p
      rw [hrec] at hspec
      simp only [Option.map] at hspec
      rw [← hspec]
      have hb := unpackAuxFast_bounds st b hstop (stop - start) start hp vs pos' hrec
      by_cases hfin : pos' = stop
      · rw [hfin]
        have hnil : sliceList b stop stop = [] := by
          apply sliceList_nil_of_le; omega
        simp [hnil]
      · have hlt : pos' < stop := by omega
        have hcons := sliceList_cons (b := b) hlt hstop
        simp [hfin, hcons, List.isEmpty]


private inductive FastPiece where
  | full (v : Val)
  | body (s : Schema) (start stop : Nat)

private def embedPieceFast (b : Bytes) (stop : Nat) :
    FastPiece × Nat → Piece × ByteList
  | (.full v, pos') => (.full v, sliceList b pos' stop)
  | (.body s cs ce, pos') => (.body s (sliceList b cs ce), sliceList b pos' stop)

private def parsePieceFast (ty : FieldTy) (wt : Nat) (b : Bytes) (stop : Nat)
    (pos : Nat) : Option (FastPiece × Nat) :=
  if wt = ty.expectedWire.code then
    match ty with
    | .scalar st =>
        match parseScalarPayloadFast st b stop pos with
        | some (v, pos') => some (.full (.scalar v), pos')
        | none => none
    | .optional st =>
        match parseScalarPayloadFast st b stop pos with
        | some (v, pos') => some (.full (.scalar v), pos')
        | none => none
    | .message s =>
        match parseLenFast b stop pos with
        | some (cs, ce) => some (.body s cs ce, ce)
        | none => none
    | .oneof _ (.scalar st) =>
        match parseScalarPayloadFast st b stop pos with
        | some (v, pos') => some (.full (.scalar v), pos')
        | none => none
    | .oneof _ (.message s) =>
        match parseLenFast b stop pos with
        | some (cs, ce) => some (.body s cs ce, ce)
        | none => none
    | .repeated t =>
        match t with
        | .scalar st =>
            if st.packable then
              match parseLenFast b stop pos with
              | some (cs, ce) =>
                  match unpackFast st b ce cs with
                  | none => none
                  | some vs =>
                      if vs.isEmpty then none else some (.full (.repeated vs), ce)
              | none => none
            else
              match parseScalarPayloadFast st b stop pos with
              | some (v, pos') => some (.full (.scalar v), pos')
              | none => none
        | .message s =>
            match parseLenFast b stop pos with
            | some (cs, ce) => some (.body s cs ce, ce)
            | none => none
  else none


private theorem parsePieceFast_spec (ty : FieldTy) (wt : Nat) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) (pos : Nat) :
    Option.map (embedPieceFast b stop) (parsePieceFast ty wt b stop pos)
      = parsePiece ty wt (sliceList b pos stop) := by
  by_cases hwt : wt = ty.expectedWire.code
  · cases ty with
    | scalar st =>
        simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
        cases hp : parseScalarPayloadFast st b stop pos with
        | none =>
            have hs := parseScalarPayloadFast_spec st b hstop pos
            rw [hp] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp
        | some p =>
            obtain ⟨v, pos'⟩ := p
            have hs := parseScalarPayloadFast_spec st b hstop pos
            rw [hp] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp [embedPieceFast, Option.map]
    | optional st =>
        simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
        cases hp : parseScalarPayloadFast st b stop pos with
        | none =>
            have hs := parseScalarPayloadFast_spec st b hstop pos
            rw [hp] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp
        | some p =>
            obtain ⟨v, pos'⟩ := p
            have hs := parseScalarPayloadFast_spec st b hstop pos
            rw [hp] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp [embedPieceFast, Option.map]
    | message s =>
        simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
        cases hl : parseLenFast b stop pos with
        | none =>
            have hs := parseLenFast_spec b hstop pos
            rw [hl] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp
        | some p =>
            obtain ⟨cs, ce⟩ := p
            have hs := parseLenFast_spec b hstop pos
            rw [hl] at hs
            simp only [Option.map] at hs
            rw [← hs]
            simp [embedPieceFast, Option.map]
    | oneof g m =>
        cases m with
        | scalar st =>
            simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
            cases hp : parseScalarPayloadFast st b stop pos with
            | none =>
                have hs := parseScalarPayloadFast_spec st b hstop pos
                rw [hp] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp
            | some p =>
                obtain ⟨v, pos'⟩ := p
                have hs := parseScalarPayloadFast_spec st b hstop pos
                rw [hp] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp [embedPieceFast, Option.map]
        | message s =>
            simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
            cases hl : parseLenFast b stop pos with
            | none =>
                have hs := parseLenFast_spec b hstop pos
                rw [hl] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp
            | some p =>
                obtain ⟨cs, ce⟩ := p
                have hs := parseLenFast_spec b hstop pos
                rw [hl] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp [embedPieceFast, Option.map]
    | repeated t =>
        cases t with
        | scalar st =>
            simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
            by_cases hpk : st.packable = true
            · simp only [ite_eq_left hpk]
              cases hl : parseLenFast b stop pos with
              | none =>
                  have hs := parseLenFast_spec b hstop pos
                  rw [hl] at hs
                  simp only [Option.map] at hs
                  rw [← hs]
                  simp
              | some p =>
                  obtain ⟨cs, ce⟩ := p
                  have hs := parseLenFast_spec b hstop pos
                  rw [hl] at hs
                  simp only [Option.map] at hs
                  have hlenb := parseLenFast_bounds b hstop hl
                  have hce : ce ≤ b.size := Nat.le_trans hlenb.2.2 hstop
                  rw [← hs]
                  have hu := unpackFast_spec (st := st) (b := b) (stop := ce) hce
                    (start := cs) hlenb.2.1
                  dsimp only
                  rw [hu]
                  cases hvs : unpack st (sliceList b cs ce) with
                  | none => simp
                  | some vs =>
                      simp only [Option.map, embedPieceFast]
                      by_cases hv : vs = []
                      · simp [hv]
                      · simp [hv]
            · simp only [ite_eq_right hpk]
              cases hp : parseScalarPayloadFast st b stop pos with
              | none =>
                  have hs := parseScalarPayloadFast_spec st b hstop pos
                  rw [hp] at hs
                  simp only [Option.map] at hs
                  rw [← hs]
                  simp
              | some p =>
                  obtain ⟨v, pos'⟩ := p
                  have hs := parseScalarPayloadFast_spec st b hstop pos
                  rw [hp] at hs
                  simp only [Option.map] at hs
                  rw [← hs]
                  simp [embedPieceFast, Option.map]
        | message s =>
            simp only [parsePieceFast, parsePiece, hwt, ↓reduceIte]
            cases hl : parseLenFast b stop pos with
            | none =>
                have hs := parseLenFast_spec b hstop pos
                rw [hl] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp
            | some p =>
                obtain ⟨cs, ce⟩ := p
                have hs := parseLenFast_spec b hstop pos
                rw [hl] at hs
                simp only [Option.map] at hs
                rw [← hs]
                simp [embedPieceFast, Option.map]
  · unfold parsePieceFast parsePiece
    simp [hwt]


private theorem parsePieceFast_facts (ty : FieldTy) (wt : Nat) (b : Bytes)
    {stop : Nat} (hstop : stop ≤ b.size) {pos pos' : Nat}
    {piece : FastPiece}
    (h : parsePieceFast ty wt b stop pos = some (piece, pos')) :
    pos < pos' ∧ pos' ≤ stop ∧
      (match piece with
       | .body _ cs ce => pos < cs ∧ cs ≤ ce ∧ ce = pos' ∧ ce ≤ stop
       | .full _ => True) := by
  cases ty with
  | scalar st =>
      by_cases hwt : wt = (FieldTy.scalar st).expectedWire.code
      · simp only [parsePieceFast, hwt, ↓reduceIte] at h
        cases hp : parseScalarPayloadFast st b stop pos with
        | none => rw [hp] at h; simp at h
        | some p =>
            obtain ⟨v, p'⟩ := p
            rw [hp] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := parseScalarPayloadFast_bounds st b hstop hp
            have hg := parseScalarPayloadFast_pos_gt st b hstop hp
            exact ⟨hg, hb.2, trivial⟩
      · simp [parsePieceFast, hwt] at h
  | optional st =>
      by_cases hwt : wt = (FieldTy.optional st).expectedWire.code
      · simp only [parsePieceFast, hwt, ↓reduceIte] at h
        cases hp : parseScalarPayloadFast st b stop pos with
        | none => rw [hp] at h; simp at h
        | some p =>
            obtain ⟨v, p'⟩ := p
            rw [hp] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := parseScalarPayloadFast_bounds st b hstop hp
            have hg := parseScalarPayloadFast_pos_gt st b hstop hp
            exact ⟨hg, hb.2, trivial⟩
      · simp [parsePieceFast, hwt] at h
  | message s =>
      by_cases hwt : wt = (FieldTy.message s).expectedWire.code
      · simp only [parsePieceFast, hwt, ↓reduceIte] at h
        cases hl : parseLenFast b stop pos with
        | none => rw [hl] at h; simp at h
        | some p =>
            obtain ⟨cs, ce⟩ := p
            rw [hl] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := parseLenFast_bounds b hstop hl
            refine ⟨by omega, hb.2.2, ?_⟩
            exact ⟨by omega, hb.2.1, rfl, hb.2.2⟩
      · simp [parsePieceFast, hwt] at h
  | oneof g m =>
      cases m with
      | scalar st =>
          by_cases hwt : wt = (FieldTy.oneof g (.scalar st)).expectedWire.code
          · simp only [parsePieceFast, hwt, ↓reduceIte] at h
            cases hp : parseScalarPayloadFast st b stop pos with
            | none => rw [hp] at h; simp at h
            | some p =>
                obtain ⟨v, p'⟩ := p
                rw [hp] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hb := parseScalarPayloadFast_bounds st b hstop hp
                have hg := parseScalarPayloadFast_pos_gt st b hstop hp
                exact ⟨hg, hb.2, trivial⟩
          · simp [parsePieceFast, hwt] at h
      | message s =>
          by_cases hwt : wt = (FieldTy.oneof g (.message s)).expectedWire.code
          · simp only [parsePieceFast, hwt, ↓reduceIte] at h
            cases hl : parseLenFast b stop pos with
            | none => rw [hl] at h; simp at h
            | some p =>
                obtain ⟨cs, ce⟩ := p
                rw [hl] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hb := parseLenFast_bounds b hstop hl
                refine ⟨by omega, hb.2.2, ?_⟩
                exact ⟨by omega, hb.2.1, rfl, hb.2.2⟩
          · simp [parsePieceFast, hwt] at h
  | repeated t =>
      cases t with
      | scalar st =>
          by_cases hwt : wt = (FieldTy.repeated (.scalar st)).expectedWire.code
          · simp only [parsePieceFast, hwt, ↓reduceIte] at h
            by_cases hpk : st.packable = true
            · simp only [ite_eq_left hpk] at h
              cases hl : parseLenFast b stop pos with
              | none => rw [hl] at h; simp at h
              | some p =>
                  obtain ⟨cs, ce⟩ := p
                  rw [hl] at h
                  simp only at h
                  cases hu : unpackFast st b ce cs with
                  | none => rw [hu] at h; simp at h
                  | some vs =>
                      rw [hu] at h
                      simp only at h
                      by_cases hv : vs.isEmpty = true
                      · rw [ite_eq_left hv] at h; simp at h
                      · rw [ite_eq_right hv] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        have hb := parseLenFast_bounds b hstop hl
                        exact ⟨by omega, hb.2.2, trivial⟩
            · simp only [ite_eq_right hpk] at h
              cases hp : parseScalarPayloadFast st b stop pos with
              | none => rw [hp] at h; simp at h
              | some p =>
                  obtain ⟨v, p'⟩ := p
                  rw [hp] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hb := parseScalarPayloadFast_bounds st b hstop hp
                  have hg := parseScalarPayloadFast_pos_gt st b hstop hp
                  exact ⟨hg, hb.2, trivial⟩
          · simp [parsePieceFast, hwt] at h
      | message s =>
          by_cases hwt : wt = (FieldTy.repeated (.message s)).expectedWire.code
          · simp only [parsePieceFast, hwt, ↓reduceIte] at h
            cases hl : parseLenFast b stop pos with
            | none => rw [hl] at h; simp at h
            | some p =>
                obtain ⟨cs, ce⟩ := p
                rw [hl] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hb := parseLenFast_bounds b hstop hl
                refine ⟨by omega, hb.2.2, ?_⟩
                exact ⟨by omega, hb.2.1, rfl, hb.2.2⟩
          · simp [parsePieceFast, hwt] at h


private def decodeBodyFastAux (fuel : Nat) (s : Schema) (last : Nat) (b : Bytes)
    (pos stop : Nat) : Option (Msg × Nat) :=
  match fuel with
  | 0 => if pos < stop then none else some ([], pos)
  | fuel + 1 =>
      if pos < stop then
        match varintDecodeFast b stop pos with
        | none => none
        | some (key, pos1) =>
            match findField s (key / 8) with
            | none => none
            | some ty =>
                if key / 8 < last then none
                else if (decide (key / 8 = last) && !ty.isMulti) = true then none
                else
                  match parsePieceFast ty (key % 8) b stop pos1 with
                  | none => none
                  | some (pr, pos2) =>
                      match decodeBodyFastAux fuel s (key / 8) b pos2 stop with
                      | none => none
                      | some (rest, pos3) =>
                          match pr with
                          | .full v => some ((key / 8, v) :: rest, pos3)
                          | .body sch cs ce =>
                              match decodeBodyFastAux fuel sch 0 b cs ce with
                              | none => none
                              | some (sub, _) =>
                                  match assemble ty sub with
                                  | none => none
                                  | some v => some ((key / 8, v) :: rest, pos3)
      else some ([], pos)

def decodeBodyCanonFast (s : CanonicalSchema) (b : Bytes) : Option Msg :=
  match decodeBodyFastAux b.size s.fields 0 b 0 b.size with
  | none => none
  | some p => if canonMsgRaw s.fields p.1 then some p.1 else none


private theorem decodeBodyFastAux_spec (b : Bytes) :
    ∀ fuel (s : Schema) (last : Nat) (pos stop : Nat),
      pos ≤ stop → stop ≤ b.size → stop - pos ≤ fuel →
      Option.map Prod.fst (decodeBodyFastAux fuel s last b pos stop)
        = decodeBodyRaw s last (sliceList b pos stop) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s last pos stop hp hs hfuel
      have hge : stop ≤ pos := by omega
      have hnil : sliceList b pos stop = [] := sliceList_nil_of_le (b := b) hge
      rw [decodeBodyFastAux.eq_1, hnil, decodeBodyRaw.eq_1]
      have hnot : ¬ pos < stop := by omega
      simp [hnot]
  | succ fuel ih =>
      intro s last pos stop hp hs hfuel
      by_cases hlt : pos < stop
      · have hcons := sliceList_cons (b := b) hlt hs
        rw [decodeBodyFastAux.eq_2]
        simp only [ite_eq_left hlt]
        rw [hcons, decodeBodyRaw.eq_2]
        cases hvar : varintDecodeFast b stop pos with
        | none =>
            have hv := varintDecodeFast_spec b hs pos
            rw [hvar] at hv
            simp only [Option.map] at hv
            rw [hcons] at hv
            rw [← hv]
            simp
        | some p =>
            obtain ⟨key, pos1⟩ := p
            have hv := varintDecodeFast_spec b hs pos
            rw [hvar] at hv
            simp only [Option.map] at hv
            rw [hcons] at hv
            have hvb := varintDecodeFast_bounds b hs hvar
            have hvg := varintDecodeFast_pos_gt b hs hvar
            rw [← hv]
            dsimp only
            cases hfind : findField s (key / 8) with
            | none =>
                dsimp only
                simp
            | some ty =>
                dsimp only
                by_cases hnum : key / 8 < last
                · simp [hnum]
                · simp only [hnum, ↓reduceIte]
                  by_cases hcond : (decide (key / 8 = last) && !ty.isMulti) = true
                  · simp [hcond]
                  · simp [hcond]
                    cases hpce : parsePieceFast ty (key % 8) b stop pos1 with
                    | none =>
                        have hp := parsePieceFast_spec ty (key % 8) b hs pos1
                        rw [hpce] at hp
                        simp only [Option.map] at hp
                        rw [← hp]
                        simp
                    | some q =>
                        obtain ⟨pr, pos2⟩ := q
                        have hp := parsePieceFast_spec ty (key % 8) b hs pos1
                        rw [hpce] at hp
                        simp only [Option.map] at hp
                        have hpf := parsePieceFast_facts ty (key % 8) b hs hpce
                        have hrestInv : stop - pos2 ≤ fuel := by omega
                        have hrest := ih s (key / 8) pos2 stop hpf.2.1 hs hrestInv
                        rw [← hp]
                        cases pr with
                        | full v =>
                            simp only [embedPieceFast]
                            cases hr : decodeBodyFastAux fuel s (key / 8) b pos2 stop with
                            | none =>
                                rw [hr] at hrest
                                simp only [Option.map] at hrest
                                rw [← hrest]
                                simp
                            | some r =>
                                obtain ⟨rest, pos3⟩ := r
                                rw [hr] at hrest
                                simp only [Option.map] at hrest
                                rw [← hrest]
                                simp
                        | body sch cs ce =>
                            simp only [embedPieceFast]
                            have hbody : pos1 < cs ∧ cs ≤ ce ∧ ce = pos2 ∧ ce ≤ stop := by
                              simpa using hpf.2.2
                            obtain ⟨hpos1cs, hcsce, hceEq, hceStop⟩ := hbody
                            have hnestInv : ce - cs ≤ fuel := by omega
                            have hceB : ce ≤ b.size := Nat.le_trans hceStop hs
                            have hnest := ih sch 0 cs ce (by omega) hceB hnestInv
                            cases hr : decodeBodyFastAux fuel s (key / 8) b pos2 stop with
                            | none =>
                                rw [hr] at hrest
                                simp only [Option.map] at hrest
                                rw [← hrest]
                                simp
                            | some r =>
                                obtain ⟨rest, pos3⟩ := r
                                rw [hr] at hrest
                                simp only [Option.map] at hrest
                                rw [← hrest]
                                cases hn : decodeBodyFastAux fuel sch 0 b cs ce with
                                | none =>
                                    rw [hn] at hnest
                                    simp only [Option.map] at hnest
                                    rw [← hnest]
                                    simp
                                | some q2 =>
                                    obtain ⟨sub, posSub⟩ := q2
                                    rw [hn] at hnest
                                    simp only [Option.map] at hnest
                                    rw [← hnest]
                                    dsimp only
                                    cases ha : assemble ty sub with
                                    | none => simp
                                    | some v => simp
      · have hnil : sliceList b pos stop = [] := sliceList_nil_of_le (b := b) (by omega)
        rw [decodeBodyFastAux.eq_2, ite_eq_right hlt, hnil, decodeBodyRaw.eq_1]
        simp


private theorem sliceList_zero_size (b : Bytes) :
    sliceList b 0 b.size = Bytes.toByteList b := by
  simp only [sliceList, List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero]
  rw [← toByteList_length b]
  exact List.take_length

def decodeBodySliceFast (s : Schema) (b : Bytes) : Option Msg :=
  Option.map Prod.fst (decodeBodyFastAux b.size s 0 b 0 b.size)

private theorem decodeBodySliceFast_eq (s : Schema) (b : Bytes) :
    decodeBodySliceFast s b = decodeBodySlice s b := by
  unfold decodeBodySliceFast decodeBodySlice
  have h := decodeBodyFastAux_spec b b.size s 0 0 b.size (Nat.zero_le b.size)
    (Nat.le_refl b.size) (by simp)
  rw [sliceList_zero_size] at h
  exact h

@[csimp] theorem decodeBodySlice_eq_fast : @decodeBodySlice = @decodeBodySliceFast := by
  funext s b
  exact (decodeBodySliceFast_eq s b).symm


private theorem decodeBodyCanonFast_eq (s : CanonicalSchema) (b : Bytes) :
    decodeBodyCanonFast s b = decodeBodyCanon s b := by
  unfold decodeBodyCanonFast decodeBodyCanon
  rw [← decodeBodySliceFast_eq s.fields b]
  unfold decodeBodySliceFast
  cases haux : decodeBodyFastAux b.size s.fields 0 b 0 b.size with
  | none => simp
  | some p =>
      obtain ⟨m, pos'⟩ := p
      simp

@[csimp] theorem decodeBodyCanon_eq_fast : @decodeBodyCanon = @decodeBodyCanonFast := by
  funext s b
  exact (decodeBodyCanonFast_eq s b).symm

end CanonicalProto
