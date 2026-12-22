/-
  Canonical Protobuf: correct-by-construction message building.

  `decode` turns bytes into a `CanonicalMsg`; this file is the other producer of
  such values: *data* in the hands of a Lean program.

  A message is built in layers, and every layer removes a class of mistakes at
  the type level:

  * `Host st` — the Lean type a user holds for a scalar (`UInt32`, `Int32`,
    `Bool`, `String`, ...).  `Host.encode` maps it to the model's `SVal` and
    `Host.encode_ok` proves the result is `SVal.ok` (in range, valid UTF-8, ...,
    with UTF-8 validity delegated to Lean's own `Boolean.validateUTF8`).
  * `Slot ty` — what one schema field can hold.  A `Slot` is indexed by the
    field type, so a string cannot be put in an `int32` field; plain scalar
    slots take `Option`, where `none` means "omitted" and the smart
    constructors (`Slot.uint32`, `Slot.string`, ...) turn the proto3 default
    into `none` automatically; repeated slots are separated into packed and
    unpacked so the multiplicity invariant is part of the type.
  * `Struct s` — a field chain indexed by the schema itself: `cons` takes the
    slot for the *first* field and recurses into the rest.  Field order, field
    numbers, known-field-ness, and multiplicity are therefore guaranteed by the
    shape of the term, not checked afterwards.
  * `Struct.toMsg_canon` proves once, for every well-formed schema and every
    `Struct s`, that the assembled message is canonical; `build s` applies it
    to a `CanonicalSchema` and returns a `CanonicalMsg s`.  No proof obligation
    ever reaches the caller.

  The file also contains the algebra of the canonicity predicate (`numsOk`,
  `sortedOk`, `fieldsOk` are closed under concatenating increasing blocks) that
  the one-off proof uses.
-/
import CanonicalProtobuf.Model

namespace CanonicalProto

/-! ### Algebra of the canonicity predicate -/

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

/-! ### Schema lookup facts -/

/-- Looking up the number of the head field finds the head field. -/
@[simp] theorem findField_head (n : Nat) (ty : FieldTy) (rest : Schema) :
    findField ((n, ty) :: rest) n = some ty := by
  simp [findField, List.find?]

/-- Looking up any *other* number skips the head field. -/
theorem findField_tail {n m : Nat} {ty : FieldTy} {rest : Schema} (h : m ≠ n) :
    findField ((m, ty) :: rest) n = findField rest n := by
  have hmn : (m == n) = false := by simp [h]
  simp [findField, List.find?, hmn]

@[simp] theorem isMultiField_head (n : Nat) (ty : FieldTy) (rest : Schema) :
    isMultiField ((n, ty) :: rest) n = ty.isMulti := by
  simp [isMultiField, findField_head]

/-- `isMultiField` skips the head when looking up a different number. -/
theorem isMultiField_tail {n m : Nat} {ty : FieldTy} {rest : Schema} (h : m ≠ n) :
    isMultiField ((m, ty) :: rest) n = isMultiField rest n := by
  simp [isMultiField, findField_tail h]

/-- `sortedOk` ignores the schema head when every entry number is greater than it. -/
theorem sortedOk_cons_gt {n : Nat} {ty : FieldTy} {rest : Schema} :
    ∀ (m : Msg), (∀ e ∈ m, n < e.1) → sortedOk ((n, ty) :: rest) m = sortedOk rest m
  | [], _ => by simp [sortedOk]
  | [_], _ => by simp [sortedOk]
  | (k1, v1) :: (k2, v2) :: t, h => by
      have hk1 : n < k1 := h (k1, v1) (by simp)
      have hne : k1 ≠ n := by omega
      have ht : ∀ e ∈ (k2, v2) :: t, n < e.1 := fun e he => h e (by simp [he])
      have ih := sortedOk_cons_gt (n := n) (ty := ty) (rest := rest) ((k2, v2) :: t) ht
      simp only [sortedOk]
      rw [isMultiField_tail (m := n) (ty := ty) (rest := rest) (Nat.ne_of_lt hk1), ih]

/-- `fieldsOk` ignores entries whose numbers are all greater than the head's. -/
theorem fieldsOk_cons_gt {n : Nat} {ty : FieldTy} {rest : Schema} :
    ∀ (m : Msg), (∀ e ∈ m, n < e.1) →
      fieldsOk ((n, ty) :: rest) m = fieldsOk rest m
  | [], _ => by simp [fieldsOk]
  | (k, v) :: t, h => by
      have hk : n < k := h (k, v) (by simp)
      have hrest : ∀ e ∈ t, n < e.1 := fun e he => h e (by simp [he])
      have hfind : findField ((n, ty) :: rest) k = findField rest k :=
        findField_tail (by omega)
      simp only [fieldsOk, hfind]
      exact congrArg _ (fieldsOk_cons_gt t hrest)

/-- All field numbers of a well-formed schema are positive. -/
theorem Schema.wf_mem_pos {s : Schema} (h : Schema.wf s = true) :
    ∀ n ∈ s.map Prod.fst, 1 ≤ n := by
  induction s with
  | nil => intro n hn; simp at hn
  | cons p rest ih =>
      obtain ⟨k, ty⟩ := p
      obtain ⟨hpos, _, _, hrest, _⟩ := Schema.wf_cons h
      intro n hn
      simp only [List.map_cons, List.mem_cons] at hn
      rcases hn with rfl | hmem
      · exact hpos
      · exact ih hrest n hmem

/-- A message whose entries all have positive field numbers is `numsOk`. -/
theorem numsOk_of_pos : ∀ {m : Msg}, (∀ e ∈ m, 1 ≤ e.1) → numsOk m = true
  | [], _ => rfl
  | (k, v) :: rest, h => by
      simp only [numsOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h (k, v) (by simp),
        numsOk_of_pos (fun e he => h e (by simp [he]))⟩

/-- `oneofOkFrom` ignores a schema head whose field number is below every entry. -/
theorem oneofOkFrom_cons_gt {n : Nat} {ty : FieldTy} {rest : Schema} :
    ∀ (m : Msg), (∀ e ∈ m, n < e.1) → ∀ (used : List Nat),
      oneofOkFrom ((n, ty) :: rest) used m = oneofOkFrom rest used m := by
  intro m
  induction m with
  | nil => intro _ used; simp [oneofOkFrom]
  | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      intro hgt used
      have hk : n < k := hgt (k, v) (by simp)
      have hne : n ≠ k := by omega
      have htail : ∀ e ∈ tl, n < e.1 := fun e he => hgt e (by simp [he])
      have hf : findField ((n, ty) :: rest) k = findField rest k :=
        findField_tail hne
      unfold oneofOkFrom
      rw [hf]
      cases hfind : findField rest k with
      | none =>
          exact ih htail used
      | some ty' =>
          cases ty' with
          | oneof g m =>
              simp only [ih htail (g :: used)]
          | scalar _ =>
                  exact ih htail used
          | optional _ =>
                  exact ih htail used
          | message _ =>
                  exact ih htail used
          | repeated _ =>
                  exact ih htail used

/-- A run of entries for a non-oneof field does not affect `oneofOkFrom`. -/
theorem oneofOkFrom_block {s : Schema} {n : Nat} {ty : FieldTy} {used : List Nat}
    (hf : findField s n = some ty) (hgrp : ty.group? = none) :
    ∀ (vs : List Val) {m : Msg}, oneofOkFrom s used m = true →
      oneofOkFrom s used (vs.map (fun v => (n, v)) ++ m) = true := by
  intro vs
  induction vs with
  | nil => intro m hm; simpa using hm
  | cons v vs ih =>
      intro m hm
      rw [List.map_cons, List.cons_append]
      have hstep : oneofOkFrom s used ((n, v) :: (vs.map (fun v => (n, v)) ++ m)) =
          oneofOkFrom s used (vs.map (fun v => (n, v)) ++ m) := by
        rw [oneofOkFrom.eq_2 s used n v (vs.map (fun v => (n, v)) ++ m)]
        rw [hf]
        cases ty with
        | scalar _ => rfl
        | optional _ => rfl
        | message _ => rfl
        | repeated _ => rfl
        | oneof g mm => simp [FieldTy.group?] at hgrp
      rw [hstep]
      exact ih hm

/-! ### Proof-carrying values -/

/-- A single field occurrence value, together with the proof that it is
canonical for its field type. -/
structure Wrapped (ty : FieldTy) where
  val : Val
  canon : canonField ty val = true

/-- Escape hatch: wrap a raw value after checking it (`none` if it is not
canonical for `ty`). -/
def Wrapped.of? (ty : FieldTy) (v : Val) : Option (Wrapped ty) :=
  if h : canonField ty v = true then some ⟨v, h⟩ else none

/-- A nonempty packed run of scalars, all in range. -/
structure PackedRun (st : ScalarTy) where
  vs : List SVal
  nonempty : vs ≠ []
  ok : ∀ v ∈ vs, SVal.ok st v = true

/-- One occurrence of an unpacked repeated scalar. -/
structure UnpackedElem (st : ScalarTy) where
  v : SVal
  ok : SVal.ok st v = true

/-! ### Slots: what one field can hold -/

/-- The content of one field of a message, indexed by the field's type.  The
constructors mirror the four `FieldTy` shapes; the packed/unpacked split of
repeated scalars is in the index, so multiplicity is enforced by the type. -/
inductive Slot : FieldTy → Type where
  | scalar {st : ScalarTy} (v : Option (Wrapped (.scalar st))) : Slot (.scalar st)
  | optional {st : ScalarTy} (v : Option (Wrapped (.optional st))) : Slot (.optional st)
  | message {sub : Schema} (m : Option (CanonMsg sub)) : Slot (.message sub)
  | oneofScalar {g : Nat} {st : ScalarTy}
      (v : Option (Wrapped (.oneof g (.scalar st)))) : Slot (.oneof g (.scalar st))
  | oneofMessage {g : Nat} {sub : Schema} (m : Option (CanonMsg sub)) :
      Slot (.oneof g (.message sub))
  | repPacked {st : ScalarTy} (h : st.packable = true) (run : Option (PackedRun st)) :
      Slot (.repeated (.scalar st))
  | repUnpacked {st : ScalarTy} (h : st.packable = false) (es : List (UnpackedElem st)) :
      Slot (.repeated (.scalar st))
  | repMessage {sub : Schema} (ms : List (CanonMsg sub)) : Slot (.repeated (.message sub))

/-- The list of field values a slot contributes (`[]` for an absent field). -/
def Slot.vals {ty : FieldTy} : Slot ty → List Val
  | .scalar none => []
  | .scalar (some w) => [w.val]
  | .optional none => []
  | .optional (some w) => [w.val]
  | .message none => []
  | .message (some m) => [.message m.val]
  | .oneofScalar none => []
  | .oneofScalar (some w) => [w.val]
  | .oneofMessage none => []
  | .oneofMessage (some m) => [.message m.val]
  | .repPacked _ none => []
  | .repPacked _ (some run) => [.repeated run.vs]
  | .repUnpacked _ es => es.map (fun e => .scalar e.v)
  | .repMessage ms => ms.map (fun m => .message m.val)

/-- Every value a slot contributes is canonical for the slot's field type. -/
theorem Slot.vals_canon {ty : FieldTy} (slot : Slot ty) :
    ∀ v ∈ Slot.vals slot, canonField ty v = true := by
  cases slot with
  | scalar w =>
      cases w with
      | none => intro v hv; simp [Slot.vals] at hv
      | some w => intro v hv; simp [Slot.vals] at hv; subst hv; exact w.canon
  | optional w =>
      cases w with
      | none => intro v hv; simp [Slot.vals] at hv
      | some w => intro v hv; simp [Slot.vals] at hv; subst hv; exact w.canon
  | message m =>
      cases m with
      | none => intro v hv; simp [Slot.vals] at hv
      | some m =>
          intro v hv; simp [Slot.vals] at hv; subst hv
          unfold canonField
          exact m.canon
  | oneofScalar w =>
      cases w with
      | none => intro v hv; simp [Slot.vals] at hv
      | some w =>
          intro v hv; simp [Slot.vals] at hv; subst hv
          exact w.canon
  | oneofMessage m =>
      cases m with
      | none => intro v hv; simp [Slot.vals] at hv
      | some m =>
          intro v hv; simp [Slot.vals] at hv; subst hv
          unfold canonField
          exact m.canon
  | repPacked h run =>
      cases run with
      | none => intro v hv; simp [Slot.vals] at hv
      | some run =>
          intro v hv; simp [Slot.vals] at hv; subst hv
          unfold canonField canonRep
          have hne : run.vs.isEmpty = false := by
            cases hv : run.vs with
            | nil => exact absurd hv run.nonempty
            | cons a rest => simp
          simp only [h, hne, Bool.not_false, Bool.true_and, List.all_eq_true]
          intro x hx
          exact run.ok x hx
  | repUnpacked h es =>
      intro v hv
      simp only [Slot.vals, List.mem_map] at hv
      obtain ⟨e, _, rfl⟩ := hv
      unfold canonField canonRep
      simp [h, e.ok]
  | repMessage ms =>
      intro v hv
      simp only [Slot.vals, List.mem_map] at hv
      obtain ⟨m, _, rfl⟩ := hv
      unfold canonField canonRep
      exact m.canon

/-- A slot contributing more than one entry is a multi-occurrence field of the
schema whose head is that field. -/
theorem Slot.isMulti_of_length {ty : FieldTy} {n : Nat} {rest : Schema} (slot : Slot ty)
    (hlen : 1 < (Slot.vals slot).length) :
    isMultiField ((n, ty) :: rest) n = true := by
  cases slot with
  | scalar w => cases w <;> simp [Slot.vals] at hlen
  | optional w => cases w <;> simp [Slot.vals] at hlen
  | message m => cases m <;> simp [Slot.vals] at hlen
  | oneofScalar w => cases w <;> simp [Slot.vals] at hlen
  | oneofMessage m => cases m <;> simp [Slot.vals] at hlen
  | repPacked h run => cases run <;> simp [Slot.vals] at hlen
  | repUnpacked h es =>
      simp only [Slot.vals, List.length_map] at hlen
      simp [isMultiField, findField_head, FieldTy.isMulti, ElemTy.isMulti, h]
  | repMessage ms =>
      simp [isMultiField, findField_head, FieldTy.isMulti, ElemTy.isMulti]

/-! ### `Struct`: a message aligned with its schema -/

/-- A message under construction, indexed by the schema: `cons` takes the slot
for the first field and recurses into the rest.  The shape of the term already
fixes the field order and count, the number and type of every field, and its
multiplicity. -/
inductive Struct : Schema → Type where
  | nil : Struct []
  | cons {n : Nat} {ty : FieldTy} {rest : Schema} :
      Slot ty → Struct rest → Struct ((n, ty) :: rest)

/-- Assemble the raw message (entries in schema order), threading the oneof
groups already selected.  A later member of an already-selected group is
dropped; the typed code generators never produce such a `Struct`, and keeping
at most one member makes the result canonical by construction. -/
def Struct.assemble : (s : Schema) → List Nat → Struct s → Msg × List Nat
  | [], used, .nil => ([], used)
  | (n, ty) :: rest, used, .cons slot rest' =>
      match ty with
      | .oneof g _ =>
          match Slot.vals slot with
          | [] => Struct.assemble rest used rest'
          | v :: _ =>
              if g ∈ used then Struct.assemble rest used rest'
              else
                let p := Struct.assemble rest (g :: used) rest'
                ((n, v) :: p.1, p.2)
      | _ =>
          let p := Struct.assemble rest used rest'
          (((Slot.vals slot).map (fun v => (n, v))) ++ p.1, p.2)

/-- Assemble the raw message (entries in schema order). -/
def Struct.toMsg {s : Schema} (x : Struct s) : Msg := (Struct.assemble s [] x).1

/-- Every entry number of the assembled message is a schema field number. -/
theorem Struct.assemble_mem_fst : (s : Schema) → (used : List Nat) → (x : Struct s) →
    ∀ {e : Nat × Val}, e ∈ (Struct.assemble s used x).1 → e.1 ∈ s.map Prod.fst := by
  intro s
  induction s with
  | nil =>
      intro used x e h
      cases x with
      | nil => simp [Struct.assemble] at h
  | cons p rest ih =>
      obtain ⟨n, ty⟩ := p
      intro used x e h
      cases x with
      | cons slot rest' =>
          cases ty with
          | scalar st =>
              simp only [Struct.assemble, List.mem_append, List.mem_map] at h
              rcases h with ⟨v, _, hv⟩ | h
              · subst hv; simp
              · exact List.mem_cons_of_mem _ (ih used rest' h)
          | optional st =>
              simp only [Struct.assemble, List.mem_append, List.mem_map] at h
              rcases h with ⟨v, _, hv⟩ | h
              · subst hv; simp
              · exact List.mem_cons_of_mem _ (ih used rest' h)
          | message sub =>
              simp only [Struct.assemble, List.mem_append, List.mem_map] at h
              rcases h with ⟨v, _, hv⟩ | h
              · subst hv; simp
              · exact List.mem_cons_of_mem _ (ih used rest' h)
          | repeated t =>
              simp only [Struct.assemble, List.mem_append, List.mem_map] at h
              rcases h with ⟨v, _, hv⟩ | h
              · subst hv; simp
              · exact List.mem_cons_of_mem _ (ih used rest' h)
          | oneof g m =>
              unfold Struct.assemble at h
              cases m with
              | scalar st =>
                  cases slot with
                  | oneofScalar w =>
                      cases w with
                      | none =>
                          simp only [Slot.vals] at h
                          exact List.mem_cons_of_mem _ (ih used rest' h)
                      | some w =>
                          simp only [Slot.vals] at h
                          by_cases hg : g ∈ used
                          · simp only [ite_eq_left hg] at h
                            exact List.mem_cons_of_mem _ (ih used rest' h)
                          · simp only [ite_eq_right hg] at h
                            rw [List.mem_cons] at h
                            rcases h with h | h
                            · subst h; simp
                            · exact List.mem_cons_of_mem _ (ih (g :: used) rest' h)
              | message sub =>
                  cases slot with
                  | oneofMessage mo =>
                      cases mo with
                      | none =>
                          simp only [Slot.vals] at h
                          exact List.mem_cons_of_mem _ (ih used rest' h)
                      | some mo =>
                          simp only [Slot.vals] at h
                          by_cases hg : g ∈ used
                          · simp only [ite_eq_left hg] at h
                            exact List.mem_cons_of_mem _ (ih used rest' h)
                          · simp only [ite_eq_right hg] at h
                            rw [List.mem_cons] at h
                            rcases h with h | h
                            · subst h; simp
                            · exact List.mem_cons_of_mem _ (ih (g :: used) rest' h)

theorem Struct.mem_toMsg_fst {s : Schema} (x : Struct s) {e : Nat × Val}
    (h : e ∈ Struct.toMsg x) : e.1 ∈ s.map Prod.fst :=
  Struct.assemble_mem_fst s [] x h

theorem Struct.assemble_numsOk (s : Schema) (hwf : Schema.wf s = true) :
    ∀ (used : List Nat) (x : Struct s),
      numsOk (Struct.assemble s used x).1 = true := by
  intro used x
  apply numsOk_of_pos
  intro e he
  exact Schema.wf_mem_pos hwf e.1 (Struct.assemble_mem_fst s used x he)

theorem Struct.assemble_sortedOk : (s : Schema) → Schema.wf s = true →
    ∀ (used : List Nat) (x : Struct s),
      sortedOk s (Struct.assemble s used x).1 = true
  | [], _, used, .nil => by simp [Struct.assemble, sortedOk]
  | (n, ty) :: rest, hwf, used, .cons slot rest' => by
      obtain ⟨_, _, _, hwfRest, hlt⟩ := Schema.wf_cons hwf
      have hmem : ∀ (u : List Nat) {e : Nat × Val},
          e ∈ (Struct.assemble rest u rest').1 → n < e.1 := by
        intro u e he
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1
          (Struct.assemble_mem_fst rest u rest' he)
        rw [← hpe]
        exact hlt p hp
      cases ty with
      | scalar st =>
          simp only [Struct.assemble]
          refine sortedOk_append
            (sortedOk_same_num (fun hlen => Slot.isMulti_of_length slot hlen))
            (by
              rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
              exact Struct.assemble_sortedOk rest hwfRest used rest')
            ?_
          intro x hx y hy
          simp only [List.mem_map] at hx
          obtain ⟨v, _, rfl⟩ := hx
          exact hmem used hy
      | optional st =>
          simp only [Struct.assemble]
          refine sortedOk_append
            (sortedOk_same_num (fun hlen => Slot.isMulti_of_length slot hlen))
            (by
              rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
              exact Struct.assemble_sortedOk rest hwfRest used rest')
            ?_
          intro x hx y hy
          simp only [List.mem_map] at hx
          obtain ⟨v, _, rfl⟩ := hx
          exact hmem used hy
      | message sub =>
          simp only [Struct.assemble]
          refine sortedOk_append
            (sortedOk_same_num (fun hlen => Slot.isMulti_of_length slot hlen))
            (by
              rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
              exact Struct.assemble_sortedOk rest hwfRest used rest')
            ?_
          intro x hx y hy
          simp only [List.mem_map] at hx
          obtain ⟨v, _, rfl⟩ := hx
          exact hmem used hy
      | repeated t =>
          simp only [Struct.assemble]
          refine sortedOk_append
            (sortedOk_same_num (fun hlen => Slot.isMulti_of_length slot hlen))
            (by
              rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
              exact Struct.assemble_sortedOk rest hwfRest used rest')
            ?_
          intro x hx y hy
          simp only [List.mem_map] at hx
          obtain ⟨v, _, rfl⟩ := hx
          exact hmem used hy
      | oneof g m =>
          cases m with
          | scalar st =>
              cases slot with
              | oneofScalar w =>
                  cases w with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
                      exact Struct.assemble_sortedOk rest hwfRest used rest'
                  | some w =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
                        exact Struct.assemble_sortedOk rest hwfRest used rest'
                      · simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        refine sortedOk_append
                          (s := ((n, FieldTy.oneof g (MemberTy.scalar st)) :: rest))
                          (a := [(n, w.val)])
                          (b := (Struct.assemble rest (g :: used) rest').1) (by simp [sortedOk]) ?_ ?_
                        · rw [sortedOk_cons_gt _ (fun e he => hmem (g :: used) he)]
                          exact Struct.assemble_sortedOk rest hwfRest (g :: used) rest'
                        · intro x hx y hy
                          simp only [List.mem_singleton] at hx
                          subst hx
                          exact hmem (g :: used) hy
          | message sub =>
              cases slot with
              | oneofMessage mo =>
                  cases mo with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
                      exact Struct.assemble_sortedOk rest hwfRest used rest'
                  | some mo =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [sortedOk_cons_gt _ (fun e he => hmem used he)]
                        exact Struct.assemble_sortedOk rest hwfRest used rest'
                      · simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        refine sortedOk_append
                          (s := ((n, FieldTy.oneof g (MemberTy.message sub)) :: rest))
                          (a := [(n, .message mo.val)])
                          (b := (Struct.assemble rest (g :: used) rest').1) (by simp [sortedOk]) ?_ ?_
                        · rw [sortedOk_cons_gt _ (fun e he => hmem (g :: used) he)]
                          exact Struct.assemble_sortedOk rest hwfRest (g :: used) rest'
                        · intro x hx y hy
                          simp only [List.mem_singleton] at hx
                          subst hx
                          exact hmem (g :: used) hy

theorem Struct.assemble_fieldsOk : (s : Schema) → Schema.wf s = true →
    ∀ (used : List Nat) (x : Struct s),
      fieldsOk s (Struct.assemble s used x).1 = true
  | [], _, used, .nil => by simp [Struct.assemble, fieldsOk]
  | (n, ty) :: rest, hwf, used, .cons slot rest' => by
      obtain ⟨_, _, _, hwfRest, hlt⟩ := Schema.wf_cons hwf
      have hmem : ∀ (u : List Nat) {e : Nat × Val},
          e ∈ (Struct.assemble rest u rest').1 → n < e.1 := by
        intro u e he
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1
          (Struct.assemble_mem_fst rest u rest' he)
        rw [← hpe]
        exact hlt p hp
      have hfind : findField ((n, ty) :: rest) n = some ty := findField_head n ty rest
      cases ty with
      | scalar st =>
          simp only [Struct.assemble]
          refine fieldsOk_append
            (fieldsOk_map_same hfind (Slot.vals_canon slot)) ?_
          rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
          exact Struct.assemble_fieldsOk rest hwfRest used rest'
      | optional st =>
          simp only [Struct.assemble]
          refine fieldsOk_append
            (fieldsOk_map_same hfind (Slot.vals_canon slot)) ?_
          rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
          exact Struct.assemble_fieldsOk rest hwfRest used rest'
      | message sub =>
          simp only [Struct.assemble]
          refine fieldsOk_append
            (fieldsOk_map_same hfind (Slot.vals_canon slot)) ?_
          rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
          exact Struct.assemble_fieldsOk rest hwfRest used rest'
      | repeated t =>
          simp only [Struct.assemble]
          refine fieldsOk_append
            (fieldsOk_map_same hfind (Slot.vals_canon slot)) ?_
          rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
          exact Struct.assemble_fieldsOk rest hwfRest used rest'
      | oneof g m =>
          cases m with
          | scalar st =>
              cases slot with
              | oneofScalar w =>
                  cases w with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
                      exact Struct.assemble_fieldsOk rest hwfRest used rest'
                  | some w =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
                        exact Struct.assemble_fieldsOk rest hwfRest used rest'
                      · simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        simp only [fieldsOk, hfind, Bool.and_eq_true]
                        refine ⟨w.canon, ?_⟩
                        rw [fieldsOk_cons_gt _ (fun e he => hmem (g :: used) he)]
                        exact Struct.assemble_fieldsOk rest hwfRest (g :: used) rest'
          | message sub =>
              cases slot with
              | oneofMessage mo =>
                  cases mo with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
                      exact Struct.assemble_fieldsOk rest hwfRest used rest'
                  | some mo =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [fieldsOk_cons_gt _ (fun e he => hmem used he)]
                        exact Struct.assemble_fieldsOk rest hwfRest used rest'
                      · simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        simp only [fieldsOk, hfind, Bool.and_eq_true]
                        refine ⟨?_, ?_⟩
                        · unfold canonField; exact mo.canon
                        · rw [fieldsOk_cons_gt _ (fun e he => hmem (g :: used) he)]
                          exact Struct.assemble_fieldsOk rest hwfRest (g :: used) rest'

theorem Struct.assemble_oneofOkFrom : (s : Schema) → Schema.wf s = true →
    ∀ (used : List Nat) (x : Struct s),
      oneofOkFrom s used (Struct.assemble s used x).1 = true
  | [], _, used, .nil => by simp [Struct.assemble, oneofOkFrom]
  | (n, ty) :: rest, hwf, used, .cons slot rest' => by
      obtain ⟨_, _, _, hwfRest, hlt⟩ := Schema.wf_cons hwf
      have hmem : ∀ (u : List Nat) {e : Nat × Val},
          e ∈ (Struct.assemble rest u rest').1 → n < e.1 := by
        intro u e he
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1
          (Struct.assemble_mem_fst rest u rest' he)
        rw [← hpe]
        exact hlt p hp
      have hfind : findField ((n, ty) :: rest) n = some ty := findField_head n ty rest
      cases ty with
      | scalar st =>
          simp only [Struct.assemble]
          refine oneofOkFrom_block hfind rfl (Slot.vals slot) ?_
          rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
          exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
      | optional st =>
          simp only [Struct.assemble]
          refine oneofOkFrom_block hfind rfl (Slot.vals slot) ?_
          rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
          exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
      | message sub =>
          simp only [Struct.assemble]
          refine oneofOkFrom_block hfind rfl (Slot.vals slot) ?_
          rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
          exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
      | repeated t =>
          simp only [Struct.assemble]
          refine oneofOkFrom_block hfind rfl (Slot.vals slot) ?_
          rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
          exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
      | oneof g m =>
          cases m with
          | scalar st =>
              cases slot with
              | oneofScalar w =>
                  cases w with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
                      exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
                  | some w =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
                        exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
                      · have hc : used.contains g = false := by
                          cases h : used.contains g with
                          | false => rfl
                          | true => exact absurd (List.contains_iff_mem.mp h) hg
                        simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        rw [oneofOkFrom.eq_2]
                        simp only [hfind, hc, Bool.not_false, Bool.true_and]
                        rw [oneofOkFrom_cons_gt _ (fun e he => hmem (g :: used) he) (g :: used)]
                        exact Struct.assemble_oneofOkFrom rest hwfRest (g :: used) rest'
          | message sub =>
              cases slot with
              | oneofMessage mo =>
                  cases mo with
                  | none =>
                      simp only [Struct.assemble, Slot.vals]
                      rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
                      exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
                  | some mo =>
                      by_cases hg : g ∈ used
                      · simp only [Struct.assemble, Slot.vals, ite_eq_left hg]
                        rw [oneofOkFrom_cons_gt _ (fun e he => hmem used he) used]
                        exact Struct.assemble_oneofOkFrom rest hwfRest used rest'
                      · have hc : used.contains g = false := by
                          cases h : used.contains g with
                          | false => rfl
                          | true => exact absurd (List.contains_iff_mem.mp h) hg
                        simp only [Struct.assemble, Slot.vals, ite_eq_right hg]
                        rw [oneofOkFrom.eq_2]
                        simp only [hfind, hc, Bool.not_false, Bool.true_and]
                        rw [oneofOkFrom_cons_gt _ (fun e he => hmem (g :: used) he) (g :: used)]
                        exact Struct.assemble_oneofOkFrom rest hwfRest (g :: used) rest'

/-- **The construction theorem**: for every well-formed schema, the message a
`Struct` assembles to is canonical. -/
theorem Struct.toMsg_canon : (s : Schema) → Schema.wf s = true → (x : Struct s) →
    canonMsgRaw s (Struct.toMsg x) = true
  | s, hwf, x => by
      have hnums := Struct.assemble_numsOk s hwf [] x
      have hsort := Struct.assemble_sortedOk s hwf [] x
      have hfields := Struct.assemble_fieldsOk s hwf [] x
      have honeof := Struct.assemble_oneofOkFrom s hwf [] x
      simp only [Struct.toMsg, canonMsgRaw, oneofOk, hnums, hsort, hfields, honeof,
        Bool.and_self]
/-- Certified message for a raw schema (the form nested messages use). -/
def Struct.toCanonMsg (s : Schema) (h : Schema.wf s = true) (x : Struct s) : CanonMsg s :=
  ⟨Struct.toMsg x, Struct.toMsg_canon s h x⟩

/-- **Build a canonical message**: the schema is a `CanonicalSchema`, so its
well-formedness proof is already in hand and the caller supplies only data. -/
def build (s : CanonicalSchema) (x : Struct s.fields) : CanonicalMsg s :=
  ⟨Struct.toMsg x, Struct.toMsg_canon s.fields s.wf x⟩

/-! ### Host scalar values -/

/-- The Lean type a user naturally holds for each scalar type. -/
def Host : ScalarTy → Type
  | .int32 => Int32
  | .int64 => Int64
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .sint32 => Int32
  | .sint64 => Int64
  | .fixed32 => UInt32
  | .fixed64 => UInt64
  | .sfixed32 => UInt32
  | .sfixed64 => UInt64
  | .bool => Bool
  | .enum => Int32
  | .string => String
  | .bytes => Bytes
  | .uvarint => Nat

/-- Sign-extended 64-bit two's-complement pattern (used by `int32`, `int64`,
`enum`). -/
def signExt64 (i : Int) : Nat :=
  if i < 0 then (i + 2 ^ 64).toNat else i.toNat

/-- Zigzag encoding (used by `sint32`, `sint64`). -/
def zigzag (i : Int) : Nat :=
  if i < 0 then (-2 * i - 1).toNat else (2 * i).toNat

/-- Encode a host scalar value to the model's scalar representation. -/
def Host.encode : (st : ScalarTy) → Host st → SVal
  | .int32, x => .n (signExt64 x.toInt)
  | .int64, x => .n (signExt64 x.toInt)
  | .uint32, x => .n x.toNat
  | .uint64, x => .n x.toNat
  | .sint32, x => .n (zigzag x.toInt)
  | .sint64, x => .n (zigzag x.toInt)
  | .fixed32, x => .n x.toNat
  | .fixed64, x => .n x.toNat
  | .sfixed32, x => .n x.toNat
  | .sfixed64, x => .n x.toNat
  | .bool, b => .n (match (b : Bool) with | true => 1 | false => 0)
  | .enum, x => .n (signExt64 x.toInt)
  | .string, s => .s s.toUTF8
  | .bytes, b => .s b
  | .uvarint, n => .n n

private theorem int32_lo (x : Int32) : -2 ^ 31 ≤ x.toInt := by
  have h := BitVec.le_toInt (w := 32) x.toBitVec
  simpa using h

private theorem int64_lo (x : Int64) : -2 ^ 63 ≤ x.toInt := by
  have h := BitVec.le_toInt (w := 64) x.toBitVec
  simpa using h

/-- Every host scalar encodes to a value that is `SVal.ok`. -/
theorem Host.encode_ok : (st : ScalarTy) → (x : Host st) → SVal.ok st (Host.encode st x) = true
  | .int32, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      have hlo := int32_lo x
      have hlt := x.toInt_lt
      unfold signExt64
      split <;> simp_all <;> omega
  | .int64, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      have hlo := int64_lo x
      have hlt := x.toInt_lt
      unfold signExt64
      split <;> simp_all <;> omega
  | .uint32, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.true_and]
      exact UInt32.toNat_lt x
  | .uint64, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.true_and]
      exact UInt64.toNat_lt x
  | .sint32, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      have hlo := int32_lo x
      have hlt := x.toInt_lt
      unfold zigzag
      split <;> simp_all <;> omega
  | .sint64, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      have hlo := int64_lo x
      have hlt := x.toInt_lt
      unfold zigzag
      split <;> simp_all <;> omega
  | .fixed32, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨UInt32.toNat_lt x, UInt32.toNat_lt x⟩
  | .fixed64, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨UInt64.toNat_lt x, UInt64.toNat_lt x⟩
  | .sfixed32, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨UInt32.toNat_lt x, UInt32.toNat_lt x⟩
  | .sfixed64, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange, decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨UInt64.toNat_lt x, UInt64.toNat_lt x⟩
  | .bool, b => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      cases (b : Bool) <;> simp
  | .enum, x => by
      simp only [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]
      have hlo := int32_lo x
      have hlt := x.toInt_lt
      unfold signExt64
      split <;> simp_all <;> omega
  | .string, s => by
      simp [Host.encode, SVal.ok, ScalarTy.cls, utf8Valid_ofString s]
  | .bytes, b => by
      simp [Host.encode, SVal.ok, ScalarTy.cls]
  | .uvarint, n => by
      simp [Host.encode, SVal.ok, ScalarTy.cls, ScalarTy.inRange]

/-! ### Decoding host scalar values -/

/-- The proto3 default value of a scalar type.  An absent plain scalar field
means this value; it is also what `Host.decode` produces for the encodings of
absent fields. -/
def Host.default : (st : ScalarTy) → Host st
  | .int32 => (0 : Int32) | .int64 => (0 : Int64)
  | .uint32 => (0 : UInt32) | .uint64 => (0 : UInt64)
  | .sint32 => (0 : Int32) | .sint64 => (0 : Int64)
  | .fixed32 => (0 : UInt32) | .fixed64 => (0 : UInt64)
  | .sfixed32 => (0 : UInt32) | .sfixed64 => (0 : UInt64)
  | .bool => (false : Bool) | .enum => (0 : Int32)
  | .string => ("" : String) | .bytes => (ByteArray.empty : Bytes)
  | .uvarint => (0 : Nat)

private def decU32 (v : Nat) : Option UInt32 :=
  if h : v < 2 ^ 32 then some (UInt32.ofNatLT v h) else none

private def decU64 (v : Nat) : Option UInt64 :=
  if h : v < 2 ^ 64 then some (UInt64.ofNatLT v h) else none

private def decI32 (v : Nat) : Option Int32 :=
  if v < 2 ^ 31 then some (Int32.ofNat v)
  else if 2 ^ 64 - 2 ^ 31 ≤ v ∧ v < 2 ^ 64 then some (Int32.ofInt ((v : Int) - 2 ^ 64))
  else none

private def decI64 (v : Nat) : Option Int64 :=
  if v < 2 ^ 63 then some (Int64.ofNat v)
  else if 2 ^ 64 - 2 ^ 63 ≤ v ∧ v < 2 ^ 64 then some (Int64.ofInt ((v : Int) - 2 ^ 64))
  else none

/-- The inverse of `zigzag` on `Nat`: even values are non-negative originals. -/
private def unzigzag (v : Nat) : Int :=
  if v % 2 = 0 then ((v / 2 : Nat) : Int) else -(((v + 1) / 2 : Nat) : Int)

private def decS32 (v : Nat) : Option Int32 :=
  if v < 2 ^ 32 then some (Int32.ofInt (unzigzag v)) else none

private def decS64 (v : Nat) : Option Int64 :=
  if v < 2 ^ 64 then some (Int64.ofInt (unzigzag v)) else none

/-- Decode a canonical wire scalar back to its host value.  `none` for a value
that is not in the canonical range of the scalar type, or whose value tag does
not match the type. -/
def Host.decode : (st : ScalarTy) → SVal → Option (Host st)
  | .int32, .n v => decI32 v
  | .int64, .n v => decI64 v
  | .uint32, .n v => decU32 v
  | .uint64, .n v => decU64 v
  | .sint32, .n v => decS32 v
  | .sint64, .n v => decS64 v
  | .fixed32, .n v => decU32 v
  | .fixed64, .n v => decU64 v
  | .sfixed32, .n v => decU32 v
  | .sfixed64, .n v => decU64 v
  | .bool, .n v => if v = 0 then some false else if v = 1 then some true else none
  | .enum, .n v => decI32 v
  | .string, .s b => String.fromUTF8? b
  | .bytes, .s b => some b
  | .uvarint, .n v => some v
  | _, _ => none

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [h, ↓reduceDIte]
  congr 1

private theorem decU32_encode (x : UInt32) : decU32 x.toNat = some x := by
  unfold decU32
  have h : x.toNat < 2 ^ 32 := by simpa [UInt32.size] using UInt32.toNat_lt x
  simp [h]

private theorem decU64_encode (x : UInt64) : decU64 x.toNat = some x := by
  unfold decU64
  have h : x.toNat < 2 ^ 64 := by simpa [UInt64.size] using UInt64.toNat_lt x
  simp [h]

private theorem decI32_encode (x : Int32) : decI32 (signExt64 x.toInt) = some x := by
  have hlo := int32_lo x
  have hhi := x.toInt_lt
  unfold decI32 signExt64
  by_cases h : x.toInt < 0
  · simp only [h, ↓reduceIte]
    have hge : 0 ≤ x.toInt + 2 ^ 64 := by omega
    have hcast : (((x.toInt + 2 ^ 64).toNat : Nat) : Int) = x.toInt + 2 ^ 64 :=
      Int.toNat_of_nonneg hge
    have h1 : ¬ ((x.toInt + 2 ^ 64).toNat : Nat) < 2 ^ 31 := by omega
    have h2 : 2 ^ 64 - 2 ^ 31 ≤ (x.toInt + 2 ^ 64).toNat ∧
        (x.toInt + 2 ^ 64).toNat < 2 ^ 64 := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    congr 1
    apply Int32.toInt_inj.1
    rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]
    omega
  · simp only [h, ↓reduceIte]
    have hcast : ((x.toInt.toNat : Nat) : Int) = x.toInt :=
      Int.toNat_of_nonneg (by omega)
    have h2 : x.toInt.toNat < 2 ^ 31 := by omega
    simp only [h2, ↓reduceIte]
    congr 1
    apply Int32.toInt_inj.1
    rw [Int32.toInt_ofNat_of_lt h2]
    omega

private theorem decI64_encode (x : Int64) : decI64 (signExt64 x.toInt) = some x := by
  have hlo := int64_lo x
  have hhi := x.toInt_lt
  unfold decI64 signExt64
  by_cases h : x.toInt < 0
  · simp only [h, ↓reduceIte]
    have hge : 0 ≤ x.toInt + 2 ^ 64 := by omega
    have hcast : (((x.toInt + 2 ^ 64).toNat : Nat) : Int) = x.toInt + 2 ^ 64 :=
      Int.toNat_of_nonneg hge
    have h1 : ¬ ((x.toInt + 2 ^ 64).toNat : Nat) < 2 ^ 63 := by omega
    have h2 : 2 ^ 64 - 2 ^ 63 ≤ (x.toInt + 2 ^ 64).toNat ∧
        (x.toInt + 2 ^ 64).toNat < 2 ^ 64 := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    congr 1
    apply Int64.toInt_inj.1
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega
  · simp only [h, ↓reduceIte]
    have hcast : ((x.toInt.toNat : Nat) : Int) = x.toInt :=
      Int.toNat_of_nonneg (by omega)
    have h2 : x.toInt.toNat < 2 ^ 63 := by omega
    simp only [h2, ↓reduceIte]
    congr 1
    apply Int64.toInt_inj.1
    rw [Int64.toInt_ofNat_of_lt h2]
    omega

private theorem unzigzag_zigzag (i : Int) : unzigzag (zigzag i) = i := by
  unfold unzigzag zigzag
  by_cases h : i < 0
  · simp only [h, ↓reduceIte]
    have hpos : 0 ≤ -2 * i - 1 := by omega
    have hcast : ((((-2 * i - 1).toNat : Nat)) : Int) = -2 * i - 1 :=
      Int.toNat_of_nonneg hpos
    have hodd : ((-2 * i - 1).toNat : Nat) % 2 = 1 := by omega
    simp only [hodd, Nat.one_ne_zero, ↓reduceIte]
    have hdiv : ((-2 * i - 1).toNat + 1) / 2 = (-i).toNat := by omega
    rw [hdiv]
    have hc : ((((-i).toNat : Nat)) : Int) = -i := Int.toNat_of_nonneg (by omega)
    omega
  · simp only [h, ↓reduceIte]
    have hpos : 0 ≤ 2 * i := by omega
    have hcast : ((((2 * i).toNat : Nat)) : Int) = 2 * i := Int.toNat_of_nonneg hpos
    have heven : ((2 * i).toNat : Nat) % 2 = 0 := by omega
    simp only [heven, ↓reduceIte]
    have hdiv : ((2 * i).toNat : Nat) / 2 = i.toNat := by omega
    rw [hdiv]
    have hc : (((i.toNat : Nat)) : Int) = i := Int.toNat_of_nonneg (by omega)
    omega

private theorem decS32_encode (x : Int32) : decS32 (zigzag x.toInt) = some x := by
  have hlo := int32_lo x
  have hhi := x.toInt_lt
  have hz : zigzag x.toInt < 2 ^ 32 := by unfold zigzag; split <;> omega
  unfold decS32
  simp only [hz, ↓reduceIte]
  congr 1
  apply Int32.toInt_inj.1
  rw [unzigzag_zigzag]
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)

private theorem decS64_encode (x : Int64) : decS64 (zigzag x.toInt) = some x := by
  have hlo := int64_lo x
  have hhi := x.toInt_lt
  have hz : zigzag x.toInt < 2 ^ 64 := by unfold zigzag; split <;> omega
  unfold decS64
  simp only [hz, ↓reduceIte]
  congr 1
  apply Int64.toInt_inj.1
  rw [unzigzag_zigzag]
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- Every host value survives an encode/decode round trip: the wire encoding is
injective on host scalars and `Host.decode` inverts `Host.encode`. -/
theorem Host.encode_decode : (st : ScalarTy) → (x : Host st) →
    Host.decode st (Host.encode st x) = some x
  | .int32, x => decI32_encode x
  | .int64, x => decI64_encode x
  | .uint32, x => decU32_encode x
  | .uint64, x => decU64_encode x
  | .sint32, x => decS32_encode x
  | .sint64, x => decS64_encode x
  | .fixed32, x => decU32_encode x
  | .fixed64, x => decU64_encode x
  | .sfixed32, x => decU32_encode x
  | .sfixed64, x => decU64_encode x
  | .bool, b => by cases b <;> rfl
  | .enum, x => decI32_encode x
  | .string, s => fromUTF8?_toUTF8 s
  | .bytes, b => rfl
  | .uvarint, n => rfl

/-! ### User-facing slot constructors -/

namespace Slot

/-- Plain scalar slot from a host value: the proto3 default is omitted. -/
def ofHost {st : ScalarTy} (x : Host st) : Slot (.scalar st) :=
  let sv := Host.encode st x
  if h : SVal.isDefault sv = true then .scalar none
  else
    .scalar (some ⟨.scalar sv, by
      have hok : SVal.ok st sv = true := Host.encode_ok st x
      have hne : SVal.isDefault sv = false := by
        cases hd : SVal.isDefault sv <;> simp_all
      unfold canonField
      simp [hok, hne]⟩)

def string (s : String) : Slot (.scalar .string) := ofHost (st := .string) s
def bytes (b : Bytes) : Slot (.scalar .bytes) := ofHost (st := .bytes) b
def bool (b : Bool) : Slot (.scalar .bool) := ofHost (st := .bool) b
def uint32 (n : UInt32) : Slot (.scalar .uint32) := ofHost (st := .uint32) n
def uint64 (n : UInt64) : Slot (.scalar .uint64) := ofHost (st := .uint64) n
def int32 (n : Int32) : Slot (.scalar .int32) := ofHost (st := .int32) n
def int64 (n : Int64) : Slot (.scalar .int64) := ofHost (st := .int64) n
def sint32 (n : Int32) : Slot (.scalar .sint32) := ofHost (st := .sint32) n
def sint64 (n : Int64) : Slot (.scalar .sint64) := ofHost (st := .sint64) n
def fixed32 (n : UInt32) : Slot (.scalar .fixed32) := ofHost (st := .fixed32) n
def fixed64 (n : UInt64) : Slot (.scalar .fixed64) := ofHost (st := .fixed64) n
def sfixed32 (n : UInt32) : Slot (.scalar .sfixed32) := ofHost (st := .sfixed32) n
def sfixed64 (n : UInt64) : Slot (.scalar .sfixed64) := ofHost (st := .sfixed64) n
def enum (n : Int32) : Slot (.scalar .enum) := ofHost (st := .enum) n
def uvarint (n : Nat) : Slot (.scalar .uvarint) := ofHost (st := .uvarint) n

/-- An absent plain scalar field. -/
def absent {st : ScalarTy} : Slot (.scalar st) := .scalar none

/-- A present `optional` scalar slot: defaults included. -/
def opt {st : ScalarTy} (x : Host st) : Slot (.optional st) :=
  .optional (some ⟨.scalar (Host.encode st x), by
    simp only [canonField]
    exact Host.encode_ok st x⟩)

/-- An absent `optional` scalar field: no entry is emitted. -/
def absentOpt {st : ScalarTy} : Slot (.optional st) := .optional none

/-- An absent oneof scalar member. -/
def oneofScalarNone {g : Nat} {st : ScalarTy} : Slot (.oneof g (.scalar st)) :=
  .oneofScalar none

/-- A present oneof scalar member from an `Option` (explicit presence: defaults
are encoded when `some`). -/
def oneofScalarOption {g : Nat} {st : ScalarTy} :
    Option (Host st) → Slot (.oneof g (.scalar st))
  | none => .oneofScalar none
  | some x => .oneofScalar (some ⟨.scalar (Host.encode st x), by
      unfold canonField
      exact Host.encode_ok st x⟩)

/-- An absent oneof message member. -/
def oneofMessageNone {g : Nat} {sub : Schema} : Slot (.oneof g (.message sub)) :=
  .oneofMessage none

/-- A present oneof message member. -/
def oneofMsg {g : Nat} {sub : Schema} (m : CanonMsg sub) :
    Slot (.oneof g (.message sub)) :=
  .oneofMessage (some m)

/-- An `optional` scalar slot from an `Option`: `none` means absent. -/
def ofOption {st : ScalarTy} : Option (Host st) → Slot (.optional st)
  | none => .optional none
  | some x => opt (st := st) x

/-- A nested message slot. -/
def msg {sub : Schema} (m : CanonMsg sub) : Slot (.message sub) := .message (some m)

/-- An absent nested message. -/
def absentMsg {sub : Schema} : Slot (.message sub) := .message none

/-- A packed repeated scalar slot (empty list = absent). -/
def ofPacked {st : ScalarTy} (h : st.packable = true) (xs : List (Host st)) :
    Slot (.repeated (.scalar st)) :=
  match xs with
  | [] => .repPacked h none
  | x :: rest =>
      .repPacked h (some ⟨(x :: rest).map (Host.encode st), by simp, by
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨y, _, rfl⟩ := hv
        exact Host.encode_ok st y⟩)

/-- An unpacked repeated scalar slot (one entry per element). -/
def ofUnpacked {st : ScalarTy} (h : st.packable = false) (xs : List (Host st)) :
    Slot (.repeated (.scalar st)) :=
  .repUnpacked h (xs.map fun x => ⟨Host.encode st x, Host.encode_ok st x⟩)

def repUint32 (xs : List UInt32) : Slot (.repeated (.scalar .uint32)) := ofPacked rfl xs
def repUint64 (xs : List UInt64) : Slot (.repeated (.scalar .uint64)) := ofPacked rfl xs
def repInt32 (xs : List Int32) : Slot (.repeated (.scalar .int32)) := ofPacked rfl xs
def repInt64 (xs : List Int64) : Slot (.repeated (.scalar .int64)) := ofPacked rfl xs
def repSint32 (xs : List Int32) : Slot (.repeated (.scalar .sint32)) := ofPacked rfl xs
def repSint64 (xs : List Int64) : Slot (.repeated (.scalar .sint64)) := ofPacked rfl xs
def repFixed32 (xs : List UInt32) : Slot (.repeated (.scalar .fixed32)) := ofPacked rfl xs
def repFixed64 (xs : List UInt64) : Slot (.repeated (.scalar .fixed64)) := ofPacked rfl xs
def repSfixed32 (xs : List UInt32) : Slot (.repeated (.scalar .sfixed32)) := ofPacked rfl xs
def repSfixed64 (xs : List UInt64) : Slot (.repeated (.scalar .sfixed64)) := ofPacked rfl xs
def repBool (xs : List Bool) : Slot (.repeated (.scalar .bool)) := ofPacked rfl xs
def repEnum (xs : List Int32) : Slot (.repeated (.scalar .enum)) := ofPacked rfl xs
def repUvarint (xs : List Nat) : Slot (.repeated (.scalar .uvarint)) := ofPacked rfl xs
def repString (xs : List String) : Slot (.repeated (.scalar .string)) := ofUnpacked rfl xs
def repBytes (xs : List Bytes) : Slot (.repeated (.scalar .bytes)) := ofUnpacked rfl xs

/-- A repeated scalar slot, packed or unpacked according to the scalar type. -/
def ofScalarList {st : ScalarTy} (xs : List (Host st)) : Slot (.repeated (.scalar st)) :=
  match h : st.packable with
  | true => ofPacked h xs
  | false => ofUnpacked h xs

/-- A repeated nested-message slot (one entry per element). -/
def ofMessages {sub : Schema} (ms : List (CanonMsg sub)) : Slot (.repeated (.message sub)) :=
  .repMessage ms

end Slot

end CanonicalProto
