/-
  Canonical Protobuf: proof-carrying message construction.

  Codecs assemble messages from field descriptors (`CanonField`): each
  descriptor carries its field number, schema type, multiplicity, encoded
  values, the field-level canonicity proof, and (for singular fields) the
  at-most-one-occurrence side condition.  A descriptor list that matches a
  `CanonicalSchema` passes `fieldChecks`; `canonMsg_of_checks` turns that
  decidable check into message canonicity in one step.

  Because the schema is a `CanonicalSchema`, well-formedness (positive,
  bounded, strictly increasing field numbers and recursively well-formed
  nested messages) is already a type-level invariant: `fieldChecks` only has
  to verify that the descriptors match the schema, not re-validate the schema
  itself.
-/
import CanonicalProtobuf.SchemaSource

namespace CanonicalProto

/-! ### Assembling messages from field lists -/

/-- Assemble a message from a list of `(field number, values)` entries, dropping absent fields.
Field numbers must increase; a repeated field carries one entry with one value per element, and a
singular field carries a list of length at most one. -/
def mkMsg (_s : Schema) : List (Nat × List Val) → Msg
  | [] => []
  | (n, vs) :: rest => vs.map (fun v => (n, v)) ++ mkMsg _s rest

theorem numsOk_append {a b : Msg} (ha : numsOk a = true) (hb : numsOk b = true) :
    numsOk (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons e rest ih =>
    obtain ⟨n, v⟩ := e
    have hgoal : ((n, v) :: rest) ++ b = (n, v) :: (rest ++ b) := by simp
    rw [hgoal]
    rw [numsOk] at ha ⊢
    simp only [Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

theorem numsOk_map_same {n : Nat} {vs : List Val} (h : 1 ≤ n) :
    numsOk (vs.map (fun v => (n, v))) = true := by
  induction vs with
  | nil => simp [numsOk]
  | cons v rest ih =>
    rw [List.map_cons, numsOk]
    simp [h, ih]

theorem fieldsOk_append {s : Schema} {a b : Msg}
    (ha : fieldsOk s a = true) (hb : fieldsOk s b = true) :
    fieldsOk s (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons e rest ih =>
    obtain ⟨n, v⟩ := e
    have hgoal : ((n, v) :: rest) ++ b = (n, v) :: (rest ++ b) := by simp
    rw [hgoal]
    rw [fieldsOk] at ha ⊢
    simp only [Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

theorem fieldsOk_map_same {s : Schema} {n : Nat} {vs : List Val} {ty : FieldTy}
    (hf : findField s n = some ty) (hc : ∀ v ∈ vs, canonField ty v = true) :
    fieldsOk s (vs.map (fun v => (n, v))) = true := by
  induction vs with
  | nil => simp [fieldsOk]
  | cons v rest ih =>
    rw [List.map_cons, fieldsOk]
    simp only [Bool.and_eq_true]
    refine ⟨?_, ih (fun w hw => hc w (List.mem_cons_of_mem _ hw))⟩
    simp [hf, hc v (List.mem_cons_self ..)]

theorem mem_mkMsg_fst {s : Schema} {fs : List (Nat × List Val)} {e : Nat × Val}
    (h : e ∈ mkMsg s fs) : e.1 ∈ fs.map Prod.fst := by
  induction fs with
  | nil => simp [mkMsg] at h
  | cons p rest ih =>
    obtain ⟨n, vs⟩ := p
    rw [mkMsg, List.mem_append] at h
    rcases h with h | h
    · simp only [List.mem_map] at h
      obtain ⟨v, _, rfl⟩ := h
      simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- `sortedOk` composes across a concatenation whose boundary is strictly increasing. -/
theorem sortedOk_append {s : Schema} {a b : Msg}
    (ha : sortedOk s a = true) (hb : sortedOk s b = true)
    (h : ∀ x ∈ a, ∀ y ∈ b, x.1 < y.1) : sortedOk s (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons e rest ih =>
    obtain ⟨n, v⟩ := e
    cases rest with
    | nil =>
      cases b with
      | nil => simp [sortedOk]
      | cons e2 rest2 =>
        obtain ⟨n2, v2⟩ := e2
        have hlt : n < n2 := h (n, v) (by simp) (n2, v2) (by simp)
        have hb' : sortedOk s ((n2, v2) :: rest2) = true := hb
        have h1 : sortedOk s ((n, v) :: (n2, v2) :: rest2) = true := by
          simp only [sortedOk]
          simp [hlt, hb']
        simpa [List.singleton_append] using h1
    | cons e2 rest2 =>
      obtain ⟨n2, v2⟩ := e2
      have ha' : sortedOk s ((n, v) :: (n2, v2) :: rest2) = true := ha
      rw [sortedOk] at ha'
      simp only [Bool.and_eq_true] at ha'
      obtain ⟨hcond, hrest⟩ := ha'
      have ihb : sortedOk s ((n2, v2) :: rest2 ++ b) = true :=
        ih hrest (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y hy)
      have hassoc : ((n, v) :: (n2, v2) :: rest2) ++ b = (n, v) :: (n2, v2) :: (rest2 ++ b) := by
        simp
      rw [hassoc, sortedOk]
      simp only [Bool.and_eq_true]
      exact ⟨hcond, ihb⟩

/-- A run of values all carrying the same field number is sorted when the field is
multi-occurrence (or the run has at most one element). -/
theorem sortedOk_same_num {s : Schema} {n : Nat} {vs : List Val}
    (hm : 1 < vs.length → isMultiField s n = true) :
    sortedOk s (vs.map fun v => (n, v)) = true := by
  induction vs with
  | nil => simp [sortedOk]
  | cons w ws ih =>
    cases ws with
    | nil => simp [sortedOk]
    | cons w2 ws2 =>
      have hmul : isMultiField s n = true := hm (by simp)
      have ih' : sortedOk s ((w2 :: ws2).map fun v => (n, v)) = true :=
        ih (fun hlt => hm (by simp))
      have hstep : sortedOk s ((n, w) :: (n, w2) :: ws2.map (fun v => (n, v))) = true := by
        rw [sortedOk]
        simp only [Bool.and_eq_true]
        refine ⟨?_, ih'⟩
        simp [hmul]
      exact hstep

theorem mkMsg_sorted_ok {s : Schema} {fs : List (Nat × List Val)}
    (h : (fs.map Prod.fst).Pairwise (· < ·))
    (hmulti : ∀ p ∈ fs, 1 < p.2.length → isMultiField s p.1 = true) :
    sortedOk s (mkMsg s fs) = true := by
  induction fs with
  | nil => simp [mkMsg, sortedOk]
  | cons p rest ih =>
    obtain ⟨n, vs⟩ := p
    simp only [List.map_cons, List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    have hrest := ih h2 (fun q hq => hmulti q (List.mem_cons_of_mem _ hq))
    have hvs : sortedOk s (vs.map fun v => (n, v)) = true :=
      sortedOk_same_num (fun hl => hmulti (n, vs) (List.mem_cons_self ..) hl)
    have hassoc : mkMsg s ((n, vs) :: rest) = (vs.map fun v => (n, v)) ++ mkMsg s rest := rfl
    rw [hassoc]
    refine sortedOk_append hvs hrest ?_
    intro x hx y hy
    simp only [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    have hy' : y.1 ∈ rest.map Prod.fst := mem_mkMsg_fst (s := s) hy
    exact h1 y.1 hy'

theorem mkMsg_canon {s : Schema} {fs : List (Nat × List Val)}
    (hnums : ∀ p ∈ fs, 1 ≤ p.1)
    (hsorted : (fs.map Prod.fst).Pairwise (· < ·))
    (hfields : ∀ p ∈ fs, ∃ ty, findField s p.1 = some ty ∧ ∀ v ∈ p.2, canonField ty v = true)
    (hmulti : ∀ p ∈ fs, 1 < p.2.length → isMultiField s p.1 = true) :
    canonMsgRaw s (mkMsg s fs) = true := by
  have hnumsOk : ∀ (g : List (Nat × List Val)), (∀ p ∈ g, 1 ≤ p.1) →
      numsOk (mkMsg s g) = true := by
    intro g
    induction g with
    | nil => intro _; simp [mkMsg, numsOk]
    | cons p rest ih =>
      intro hg
      obtain ⟨n, vs⟩ := p
      have hp : 1 ≤ n := hg (n, vs) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, 1 ≤ q.1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
      have heq : mkMsg s ((n, vs) :: rest) = (vs.map fun v => (n, v)) ++ mkMsg s rest := rfl
      rw [heq]
      exact numsOk_append (numsOk_map_same hp) (ih hrest)
  have hfieldsOk : ∀ (g : List (Nat × List Val)),
      (∀ p ∈ g, ∃ ty, findField s p.1 = some ty ∧ ∀ v ∈ p.2, canonField ty v = true) →
      fieldsOk s (mkMsg s g) = true := by
    intro g
    induction g with
    | nil => intro _; simp [mkMsg, fieldsOk]
    | cons p rest ih =>
      intro hg
      obtain ⟨n, vs⟩ := p
      obtain ⟨ty, hf, hc⟩ := hg (n, vs) (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      have heq : mkMsg s ((n, vs) :: rest) = (vs.map fun v => (n, v)) ++ mkMsg s rest := rfl
      rw [heq]
      exact fieldsOk_append (fieldsOk_map_same hf hc) hrest
  have hsortOk := mkMsg_sorted_ok hsorted hmulti
  simp [canonMsgRaw, hnumsOk fs hnums, hsortOk, hfieldsOk fs hfields]

/-! ### Canonical field descriptors -/

/-- Whether a field may occur once or many times. -/
inductive FieldShape where
  | single
  | multi
deriving DecidableEq

/-- A protobuf field occurrence list: its field number, schema type, multiplicity, the values it
encodes, the proof that every value is canonical for the type, and the fact that a `single` field
carries at most one value. -/
structure CanonField where
  num : Nat
  ty : FieldTy
  shape : FieldShape
  vals : List Val
  canon : ∀ v ∈ vals, canonField ty v = true
  short : shape = .single → vals.length ≤ 1

/-- The `(number, values)` pair of a descriptor, for `mkMsg`. -/
@[reducible] def CanonField.pair (f : CanonField) : Nat × List Val := (f.num, f.vals)

/-- Assemble a message from a list of field descriptors. -/
@[reducible] def fieldsToMsg (s : CanonicalSchema) (fs : List CanonField) : Msg :=
  mkMsg s.fields (fs.map fun f => (f.num, f.vals))

/-- Whether the schema has field `num` with type `ty` (checked with the library's structural
`BEq FieldTy`). -/
def fieldTyCheck (s : Schema) (num : Nat) (ty : FieldTy) : Bool :=
  match findField s num with
  | some ty' => ty' == ty
  | none => false

theorem fieldTyCheck_eq {s : Schema} {num : Nat} {ty : FieldTy}
    (h : fieldTyCheck s num ty = true) : findField s num = some ty := by
  unfold fieldTyCheck at h
  cases hf : findField s num with
  | none => simp [hf] at h
  | some ty' =>
    simp only [hf] at h
    have heq : FieldTy.beq ty' ty = true := h
    rw [FieldTy.beq_eq ty' ty heq]

/-- A list of field numbers is strictly increasing. -/
def sortedNums : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (a < b) && sortedNums (b :: r)

theorem sortedNums_pairwise {l : List Nat} (h : sortedNums l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b r =>
      rw [sortedNums] at h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
      have hlt : a < b := by simpa using h1
      have hp : (b :: r).Pairwise (· < ·) := ih h2
      have hsplit := List.pairwise_cons.mp hp
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hlt
      · exact Nat.lt_trans hlt (hsplit.1 c hc')

/-- The decidable side conditions for a descriptor list against a canonical schema: field numbers
strictly increasing, each field's type present in the schema at its number, and multiplicity
matching the schema.  Positivity of field numbers comes for free from the schema's
well-formedness proof. -/
def fieldChecks (s : CanonicalSchema) (fs : List CanonField) : Bool :=
  sortedNums (fs.map (fun f => f.num)) &&
  fs.all (fun f => fieldTyCheck s.fields f.num f.ty) &&
  fs.all (fun f => match f.shape with
    | .single => true
    | .multi => isMultiField s.fields f.num)

/-- **The single canonicity theorem**: a descriptor list passing `fieldChecks` against a canonical
schema assembles into a canonical message. -/
theorem canonMsg_of_checks {s : CanonicalSchema} {fs : List CanonField}
    (h : fieldChecks s fs = true) :
    canonMsg s (fieldsToMsg s fs) = true := by
  unfold fieldChecks at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hsort, hfind⟩, hmulti⟩ := h
  simp only [List.all_eq_true] at hfind hmulti
  apply mkMsg_canon
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    have hty := fieldTyCheck_eq (hfind f hf)
    exact findField_pos_of_wf s.fields s.wf f.num f.ty hty
  · have h := sortedNums_pairwise hsort
    simpa [List.map_map, Function.comp_def, CanonField.pair] using h
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    exact ⟨f.ty, fieldTyCheck_eq (hfind f hf), f.canon⟩
  · intro p hp hlen
    simp only [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    cases hs : f.shape with
    | multi =>
      have := hmulti f hf
      simpa [hs] using this
    | single =>
      have := f.short hs
      simp only at hlen
      omega

end CanonicalProto
