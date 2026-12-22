/-
  Canonical Protobuf: payload-level correctness.

  The wire codecs of `Decode.lean` invert the encoder at the level of scalar
  payloads, length prefixes, packed runs and single field pieces:

  * sound: a successful parse re-encodes to exactly the bytes consumed;
  * complete: every canonical payload is parsed and recovered.

  Field-level and message-level correctness (`decodeBodyRaw_sound`,
  `decodeBodyRaw_complete`, the bijection) lives in `DecoderProofs.lean`.
-/
import CanonicalProtobuf.Decode

namespace CanonicalProto


theorem ok_i32_lt {st : ScalarTy} {v : Nat} (hc : st.cls = .i32)
    (h : SVal.ok st (.n v) = true) : v < 2 ^ 32 := by
  simp only [SVal.ok, hc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem ok_i64_lt {st : ScalarTy} {v : Nat} (hc : st.cls = .i64)
    (h : SVal.ok st (.n v) = true) : v < 2 ^ 64 := by
  simp only [SVal.ok, hc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem packedOf_nonempty {st : ScalarTy} {v : SVal} (hp : st.packable = true)
    (hv : SVal.ok st v = true) : 0 < (packedOf st v).length := by
  cases hc : st.cls with
  | varint =>
      cases v with
      | n v => simp only [packedOf, hc]; exact varintEncode_nonempty v
      | s b => simp [SVal.ok, hc] at hv
  | i32 =>
      cases v with
      | n v => simp only [packedOf, hc]; exact leBytes_nonempty (by omega)
      | s b => simp [SVal.ok, hc] at hv
  | i64 =>
      cases v with
      | n v => simp only [packedOf, hc]; exact leBytes_nonempty (by omega)
      | s b => simp [SVal.ok, hc] at hv
  | len => simp [ScalarTy.packable, hc] at hp

theorem packedOf_eq_payloadOf {st : ScalarTy} {v : SVal} (h : st.packable = true) :
    packedOf st v = payloadOf st v := by
  cases hc : st.cls with
  | varint | i32 | i64 => cases v <;> simp [packedOf, payloadOf, hc]
  | len => simp [ScalarTy.packable, hc] at h

theorem packConcat_cons (st : ScalarTy) (v : SVal) (vs : List SVal) :
    packConcat st (v :: vs) = packedOf st v ++ packConcat st vs := rfl

theorem packConcat_length_ge {st : ScalarTy} (hp : st.packable = true) {vs : List SVal}
    (hall : ∀ v ∈ vs, SVal.ok st v = true) : vs.length ≤ (packConcat st vs).length := by
  induction vs with
  | nil => simp [packConcat]
  | cons v vs ih =>
      have hv : SVal.ok st v = true := hall v (by simp)
      have hvs : ∀ w ∈ vs, SVal.ok st w = true := fun w hw => hall w (by simp [hw])
      rw [packConcat_cons, List.length_append]
      have := packedOf_nonempty hp hv
      have := ih hvs
      simp only [List.length_cons]
      omega

/-! ### Scalar payloads -/

theorem parseScalarPayload_sound {st : ScalarTy} {b : ByteList} {v : SVal} {r : ByteList}
    (h : parseScalarPayload st b = some (v, r)) : payloadOf st v ++ r = b := by
  cases hc : st.cls with
  | varint =>
      simp only [parseScalarPayload, hc] at h
      cases hvar : varintDecode b with
      | none => rw [hvar] at h; simp at h
      | some p =>
          obtain ⟨n, r'⟩ := p
          rw [hvar] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [payloadOf, hc]
          exact varintDecode_sound hvar
  | i32 =>
      simp only [parseScalarPayload, hc] at h
      cases hread : leRead 4 b with
      | none => rw [hread] at h; simp at h
      | some p =>
          obtain ⟨n, r'⟩ := p
          rw [hread] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [payloadOf, hc]
          exact leRead_bytes hread
  | i64 =>
      simp only [parseScalarPayload, hc] at h
      cases hread : leRead 8 b with
      | none => rw [hread] at h; simp at h
      | some p =>
          obtain ⟨n, r'⟩ := p
          rw [hread] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [payloadOf, hc]
          exact leRead_bytes hread
  | len =>
      simp only [parseScalarPayload, hc] at h
      cases hvar : varintDecode b with
      | none => rw [hvar] at h; simp at h
      | some p =>
          obtain ⟨n, r1⟩ := p
          rw [hvar] at h
          try dsimp only at h
          cases hsplit : split n r1 with
          | none => rw [hsplit] at h; simp at h
          | some q =>
              obtain ⟨chunk, r2⟩ := q
              rw [hsplit] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [payloadOf, hc, toBytes_toByteList, toBytes_size]
              have h1 : varintEncode n ++ r1 = b := varintDecode_sound hvar
              obtain ⟨h2, h3⟩ := split_sound hsplit
              rw [List.append_assoc, h2, h3]
              exact h1

theorem parseScalarPayload_complete {st : ScalarTy} {v : SVal} (rest : ByteList)
    (hok : SVal.ok st v = true) :
    parseScalarPayload st (payloadOf st v ++ rest) = some (v, rest) := by
  cases hc : st.cls with
  | varint =>
      match v, hok with
      | .n n, hok =>
          simp only [parseScalarPayload, payloadOf, hc, varintDecode_encode]
      | .s b, hok => simp [SVal.ok, hc] at hok
  | i32 =>
      match v, hok with
      | .n n, hok =>
          have hn := ok_i32_lt hc hok
          simp only [parseScalarPayload, payloadOf, hc, leRead_leBytes 4 n rest hn]
      | .s b, hok => simp [SVal.ok, hc] at hok
  | i64 =>
      match v, hok with
      | .n n, hok =>
          have hn := ok_i64_lt hc hok
          simp only [parseScalarPayload, payloadOf, hc, leRead_leBytes 8 n rest hn]
      | .s b, hok => simp [SVal.ok, hc] at hok
  | len =>
      match v, hok with
      | .n n, hok => simp [SVal.ok, hc] at hok
      | .s b, hok =>
          simp only [parseScalarPayload, payloadOf, hc, List.append_assoc, varintDecode_encode]
          rw [← toByteList_length b, split_of_length]
          dsimp only
          rw [toByteList_toBytes]

/-! ### Length-delimited payloads -/

theorem parseLen_sound {b : ByteList} {chunk r : ByteList}
    (h : parseLen b = some (chunk, r)) : b = varintEncode chunk.length ++ chunk ++ r := by
  unfold parseLen at h
  cases hvar : varintDecode b with
  | none => rw [hvar] at h; simp at h
  | some p =>
      obtain ⟨n, r1⟩ := p
      rw [hvar] at h
      try dsimp only at h
      cases hsplit : split n r1 with
      | none => rw [hsplit] at h; simp at h
      | some q =>
          obtain ⟨chunk', r'⟩ := q
          rw [hsplit] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 : varintEncode n ++ r1 = b := varintDecode_sound hvar
          obtain ⟨h2, h3⟩ := split_sound hsplit
          rw [List.append_assoc, h2, h3]
          exact h1.symm

theorem parseLen_complete (chunk rest : ByteList) :
    parseLen (varintEncode chunk.length ++ chunk ++ rest) = some (chunk, rest) := by
  unfold parseLen
  simp only [List.append_assoc, varintDecode_encode, split_of_length]

/-! ### Unpacking packed runs -/

/-- Soundness of a packed run: whatever is consumed re-packs to the input.
Strong induction on the length of the buffer. -/
theorem unpackAux_sound {st : ScalarTy} (hp : st.packable = true) :
    ∀ (b : ByteList) (vs : List SVal) (r : ByteList),
      unpackAux st b = some (vs, r) → b = packConcat st vs ++ r := by
  have key : ∀ (n : Nat) (b : ByteList), b.length ≤ n → ∀ (vs : List SVal) (r : ByteList),
      unpackAux st b = some (vs, r) → b = packConcat st vs ++ r := by
    intro n
    induction n with
    | zero =>
        intro b hb vs r h
        cases b with
        | nil =>
            rw [unpackAux.eq_1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
        | cons x xs => simp at hb
    | succ n ih =>
        intro b hb vs r h
        cases b with
        | nil =>
            rw [unpackAux.eq_1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
        | cons x xs =>
            rw [unpackAux.eq_2] at h
            cases hparse : parseScalarPayload st (x :: xs) with
            | none => rw [hparse] at h; simp at h
            | some p =>
                obtain ⟨sv, b'⟩ := p
                rw [hparse] at h
                try dsimp only at h
                cases hrec : unpackAux st b' with
                | none => rw [hrec] at h; simp at h
                | some q =>
                    obtain ⟨vs', r'⟩ := q
                    rw [hrec] at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have h1 : payloadOf st sv ++ b' = x :: xs := parseScalarPayload_sound hparse
                    have hb' : b'.length ≤ n := by
                      have h1 := parseScalarPayload_len_lt st hparse
                      simp only [List.length_cons] at hb h1 ⊢
                      omega
                    have h2 : b' = packConcat st vs' ++ r' := ih b' hb' vs' r' hrec
                    have h3 : packedOf st sv = payloadOf st sv := packedOf_eq_payloadOf hp
                    rw [packConcat_cons, h3, ← h1, h2, List.append_assoc]
  intro b vs r h
  exact key b.length b (Nat.le_refl _) vs r h

theorem unpack_sound {st : ScalarTy} (hp : st.packable = true) {b : ByteList} {vs : List SVal}
    (h : unpack st b = some vs) : b = packConcat st vs := by
  unfold unpack at h
  cases hrec : unpackAux st b with
  | none => rw [hrec] at h; simp at h
  | some q =>
      obtain ⟨vs', r⟩ := q
      rw [hrec] at h
      try dsimp only at h
      by_cases hr : r.isEmpty
      · rw [ite_eq_left hr] at h
        simp only [Option.some.injEq] at h
        subst h
        have hb := unpackAux_sound hp b vs' r hrec
        rw [hb]
        cases r with
        | nil => simp
        | cons y ys => simp at hr
      · rw [ite_eq_right hr] at h; simp at h

/-- Completeness of a packed run: it consumes exactly its own packing.
Structural induction on the element list. -/
theorem unpackAux_complete {st : ScalarTy} (hp : st.packable = true) :
    ∀ (vs : List SVal),
      (∀ v ∈ vs, SVal.ok st v = true) →
      unpackAux st (packConcat st vs) = some (vs, []) := by
  intro vs
  induction vs with
  | nil => intro _; rw [packConcat, unpackAux.eq_1]
  | cons v vs ih =>
      intro hall
      have hv : SVal.ok st v = true := hall v (by simp)
      have hvs : ∀ w ∈ vs, SVal.ok st w = true := fun w hw => hall w (by simp [hw])
      have hparse := parseScalarPayload_complete (st := st) (v := v)
        (rest := packConcat st vs) hv
      have hpay : packedOf st v = payloadOf st v := packedOf_eq_payloadOf hp
      have hne : packConcat st (v :: vs) ≠ [] := by
        rw [packConcat_cons, hpay]
        intro hnil
        have hpos := packedOf_nonempty hp hv
        rw [hpay] at hpos
        have := congrArg List.length hnil
        simp only [List.length_append, List.length_nil] at this
        omega
      cases hbuf : packConcat st (v :: vs) with
      | nil => exact absurd hbuf hne
      | cons y ys =>
          have hb : y :: ys = payloadOf st v ++ packConcat st vs := by
            rw [← hbuf, packConcat_cons, hpay]
          simp only [unpackAux]
          rw [hb, hparse]
          dsimp only
          rw [ih hvs]

theorem unpack_complete {st : ScalarTy} (hp : st.packable = true) {vs : List SVal}
    (hall : ∀ v ∈ vs, SVal.ok st v = true) :
    unpack st (packConcat st vs) = some vs := by
  unfold unpack
  rw [unpackAux_complete hp vs hall]
  simp



/-! ### Payload of parsed pieces -/

/-- Key-less payload of a complete field value. -/
def fullPayload : FieldTy → Val → ByteList
  | .scalar st, .scalar sv => payloadOf st sv
  | .optional st, .scalar sv => payloadOf st sv
  | .message s, .message m =>
      varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | .oneof _ (.scalar st), .scalar sv => payloadOf st sv
  | .oneof _ (.message s), .message m =>
      varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | .repeated (.scalar st), .repeated vs =>
      varintEncode (packConcat st vs).length ++ packConcat st vs
  | .repeated (.scalar st), .scalar sv => payloadOf st sv
  | .repeated (.message s), .message m =>
      varintEncode (encodeMsgRaw s m).length ++ encodeMsgRaw s m
  | _, _ => []

theorem parsePiece_wt {ty : FieldTy} {wt : Nat} {b : ByteList} {piece : Piece} {b2 : ByteList}
    (h : parsePiece ty wt b = some (piece, b2)) : wt = (ty.expectedWire).code := by
  unfold parsePiece at h
  by_cases hwt : wt = (ty.expectedWire).code
  · exact hwt
  · rw [ite_eq_right hwt] at h; simp at h

theorem keyBytes_nonempty (num : Nat) (wt : WireType) : 0 < (keyBytes num wt).length := by
  unfold keyBytes; exact varintEncode_nonempty _

theorem parsePiece_full_sound {ty : FieldTy} {wt : Nat} {b : ByteList} {v : Val} {b2 : ByteList}
    (h : parsePiece ty wt b = some (.full v, b2)) :
    fullPayload ty v ++ b2 = b ∧
    ∀ (num : Nat), encodeField num ty v = keyBytes num ty.expectedWire ++ fullPayload ty v := by
  have hwt := parsePiece_wt h
  unfold parsePiece at h
  rw [ite_eq_left hwt] at h
  try dsimp only at h
  cases ty with
  | scalar st =>
      try dsimp only at h
      cases hs : parseScalarPayload st b with
      | none => rw [hs] at h; simp at h
      | some q =>
          obtain ⟨sv, r⟩ := q
          rw [hs] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq, Piece.full.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simpa [fullPayload] using parseScalarPayload_sound hs, fun num => by
            rw [encodeField.eq_1, FieldTy.expectedWire, fullPayload]⟩
  | optional st =>
      try dsimp only at h
      cases hs : parseScalarPayload st b with
      | none => rw [hs] at h; simp at h
      | some q =>
          obtain ⟨sv, r⟩ := q
          rw [hs] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq, Piece.full.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simpa [fullPayload] using parseScalarPayload_sound hs, fun num => by
            rw [encodeField.eq_2, FieldTy.expectedWire, fullPayload]⟩
  | message s =>
      exfalso
      repeat' (split at h)
      all_goals simp_all
  | oneof g m =>
      cases m with
      | scalar st =>
          try dsimp only at h
          cases hs : parseScalarPayload st b with
          | none => rw [hs] at h; simp at h
          | some q =>
              obtain ⟨sv, r⟩ := q
              rw [hs] at h
              simp only [Option.map, Option.some.injEq, Prod.mk.injEq, Piece.full.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by simpa [fullPayload] using parseScalarPayload_sound hs, fun num => by
                rw [encodeField.eq_4, FieldTy.expectedWire, fullPayload]⟩
      | message s =>
          exfalso
          repeat' (split at h)
          all_goals simp_all
  | repeated t =>
      cases t with
      | scalar st =>
          dsimp only at h
          by_cases hpk : st.packable = true
          · rw [ite_eq_left hpk] at h
            try dsimp only at h
            cases hl : parseLen b with
            | none => rw [hl] at h; simp at h
            | some q =>
                obtain ⟨chunk, r⟩ := q
                rw [hl] at h
                try dsimp only at h
                cases hu : unpack st chunk with
                | none => rw [hu] at h; simp at h
                | some vs =>
                    rw [hu] at h
                    try dsimp only at h
                    by_cases hv : vs.isEmpty = true
                    · rw [ite_eq_left hv] at h; simp at h
                    · rw [ite_eq_right hv] at h
                      simp only [Option.some.injEq, Prod.mk.injEq, Piece.full.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      have h1 := parseLen_sound hl
                      have h2 := unpack_sound hpk hu
                      refine ⟨?_, fun num => ?_⟩
                      · rw [fullPayload, ← h2, h1]
                      · rw [encodeField.eq_6, ite_eq_left hpk, FieldTy.expectedWire, fullPayload,
                          List.append_assoc]
          · rw [ite_eq_right hpk] at h
            try dsimp only at h
            cases hs : parseScalarPayload st b with
            | none => rw [hs] at h; simp at h
            | some q =>
                obtain ⟨sv, r⟩ := q
                rw [hs] at h
                simp only [Option.map, Option.some.injEq, Prod.mk.injEq, Piece.full.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨by simpa [fullPayload] using parseScalarPayload_sound hs, fun num => ?_⟩
                have hne : (∀ (st' : ScalarTy) (vs : List SVal), Val.scalar sv = Val.repeated vs →
                    (ElemTy.scalar st) = ElemTy.scalar st' → False) := by
                  intro st' vs h1 h2; simp at h1
                rw [encodeField.eq_7 _ _ _ hne, FieldTy.expectedWire, fullPayload, elemPayload.eq_1]
      | message s =>
          dsimp only at h
          exfalso
          repeat' (split at h)
          all_goals simp_all

theorem parsePiece_body_sound {ty : FieldTy} {wt : Nat} {b : ByteList} {sch : Schema}
    {chunk : ByteList} {b2 : ByteList}
    (h : parsePiece ty wt b = some (.body sch chunk, b2)) :
    b = varintEncode chunk.length ++ chunk ++ b2 ∧
    ∀ (num : Nat) (sub : Msg), encodeMsgRaw sch sub = chunk →
      encodeField num ty (.message sub) =
        keyBytes num ty.expectedWire ++ (varintEncode chunk.length ++ chunk) := by
  have hwt := parsePiece_wt h
  unfold parsePiece at h
  rw [ite_eq_left hwt] at h
  try dsimp only at h
  cases ty with
  | scalar st =>
      exfalso
      repeat' (split at h)
      all_goals simp_all
  | optional st =>
      exfalso
      repeat' (split at h)
      all_goals simp_all
  | message s =>
      try dsimp only at h
      cases hl : parseLen b with
      | none => rw [hl] at h; simp at h
      | some q =>
          obtain ⟨chunk', r⟩ := q
          rw [hl] at h
          simp only [Option.some.injEq, Prod.mk.injEq, Piece.body.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          refine ⟨parseLen_sound hl, fun num sub hchunk => ?_⟩
          rw [encodeField.eq_3, FieldTy.expectedWire, ← hchunk, List.append_assoc]
  | oneof g m =>
      cases m with
      | scalar st =>
          exfalso
          repeat' (split at h)
          all_goals simp_all
      | message s =>
          try dsimp only at h
          cases hl : parseLen b with
          | none => rw [hl] at h; simp at h
          | some q =>
              obtain ⟨chunk', r⟩ := q
              rw [hl] at h
              simp only [Option.some.injEq, Prod.mk.injEq, Piece.body.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              refine ⟨parseLen_sound hl, fun num sub hchunk => ?_⟩
              rw [encodeField.eq_5, FieldTy.expectedWire, ← hchunk, List.append_assoc]
  | repeated t =>
      cases t with
      | scalar st =>
          dsimp only at h
          by_cases hpk : st.packable = true
          · rw [ite_eq_left hpk] at h
            exfalso
            repeat' (split at h)
            all_goals simp_all
          · rw [ite_eq_right hpk] at h
            exfalso
            repeat' (split at h)
            all_goals simp_all
      | message s =>
          dsimp only at h
          cases hl : parseLen b with
          | none => rw [hl] at h; simp at h
          | some q =>
              obtain ⟨chunk', r⟩ := q
              rw [hl] at h
              simp only [Option.some.injEq, Prod.mk.injEq, Piece.body.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              refine ⟨parseLen_sound hl, fun num sub hchunk => ?_⟩
              have hne : (∀ (st' : ScalarTy) (vs : List SVal), Val.message sub = Val.repeated vs →
                  (ElemTy.message s) = ElemTy.scalar st' → False) := by
                intro st' vs h1 h2; simp at h1
              rw [encodeField.eq_7 _ _ _ hne, FieldTy.expectedWire, elemPayload.eq_2, ← hchunk]

end CanonicalProto
