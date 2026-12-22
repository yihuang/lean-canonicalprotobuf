/-
  Canonical Protobuf: structural equality.

  Executable structural equality for values, messages, field types and schemas,
  together with its correctness (`beq = true ↔ a = b`) and the resulting
  `DecidableEq` instances.  None of this is needed by the codec or its
  correctness proofs: it is the tooling layer (tests, schema comparison, and
  `decide`-checked schema lookups).
-/
import CanonicalProtobuf.Model

namespace CanonicalProto

/-! ### Values and messages -/

mutual
/-- Structural equality on values (hand-written because the types are nested). -/
def valBeq : Val → Val → Bool
  | .scalar a, .scalar b => a == b
  | .message a, .message b => msgBeq a b
  | .repeated a, .repeated b =>
      a.length == b.length && (a.zip b).all (fun p => p.1 == p.2)
  | _, _ => false
def msgBeq : Msg → Msg → Bool
  | [], [] => true
  | (n1, v1) :: r1, (n2, v2) :: r2 => n1 == n2 && valBeq v1 v2 && msgBeq r1 r2
  | _, _ => false
end

instance : BEq Val := ⟨valBeq⟩
instance : BEq Msg := ⟨msgBeq⟩

private theorem zip_self_beq : ∀ (a : List SVal), (a.zip a).all (fun p => p.1 == p.2) = true
  | [] => rfl
  | x :: r => by simp [List.zip_cons_cons, zip_self_beq r]

mutual
theorem valBeq_self : ∀ (v : Val), valBeq v v = true
  | .scalar a => by simp [valBeq]
  | .message m => by simp only [valBeq]; exact msgBeq_self m
  | .repeated vs => by simp [valBeq, zip_self_beq]

theorem msgBeq_self : ∀ (m : Msg), msgBeq m m = true
  | [] => rfl
  | (n, v) :: r => by simp [msgBeq, valBeq_self, msgBeq_self r]

theorem valBeq_eq : ∀ (a b : Val), valBeq a b = true → a = b
  | .scalar a, .scalar b, h => by
      simp only [valBeq, beq_iff_eq] at h; rw [h]
  | .message a, .message b, h => by
      simp only [valBeq] at h; rw [msgBeq_eq a b h]
  | .repeated a, .repeated b, h => by
      simp only [valBeq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨hlen, hall⟩ := h
      have hlen' : a.length = b.length := by simpa using hlen
      have heq : a = b := by
        apply List.ext_getElem hlen'
        intro i h1 h2
        have hzi : i < (a.zip b).length := by
          rw [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, hlen' ▸ h2⟩
        have hh := hall _ (List.getElem_mem hzi)
        rw [List.getElem_zip] at hh
        simpa using hh
      rw [heq]
  | .scalar _, .message _, h => by simp [valBeq] at h
  | .scalar _, .repeated _, h => by simp [valBeq] at h
  | .message _, .scalar _, h => by simp [valBeq] at h
  | .message _, .repeated _, h => by simp [valBeq] at h
  | .repeated _, .scalar _, h => by simp [valBeq] at h
  | .repeated _, .message _, h => by simp [valBeq] at h

theorem msgBeq_eq : ∀ (a b : Msg), msgBeq a b = true → a = b
  | [], [], _ => rfl
  | (n1, v1) :: r1, (n2, v2) :: r2, h => by
      simp only [msgBeq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hn, hv⟩, hr⟩ := h
      rw [hn, valBeq_eq v1 v2 hv, msgBeq_eq r1 r2 hr]
  | [], _ :: _, h => by simp [msgBeq] at h
  | _ :: _, [], h => by simp [msgBeq] at h
end

theorem valBeq_iff {a b : Val} : valBeq a b = true ↔ a = b :=
  ⟨valBeq_eq a b, fun h => h ▸ valBeq_self a⟩

theorem msgBeq_iff {a b : Msg} : msgBeq a b = true ↔ a = b :=
  ⟨msgBeq_eq a b, fun h => h ▸ msgBeq_self a⟩

instance (a b : Val) : Decidable (a = b) := decidable_of_iff (valBeq a b = true) valBeq_iff
instance (a b : Msg) : Decidable (a = b) := decidable_of_iff (msgBeq a b = true) msgBeq_iff

/-! ### Field types and schemas -/

mutual
def FieldTy.beq : FieldTy → FieldTy → Bool
  | .scalar a, .scalar b => a == b
  | .message a, .message b => schemaBeq a b
  | .repeated a, .repeated b => ElemTy.beq a b
  | .optional a, .optional b => a == b
  | .oneof g a, .oneof h b => g == h && MemberTy.beq a b
  | _, _ => false

def ElemTy.beq : ElemTy → ElemTy → Bool
  | .scalar a, .scalar b => a == b
  | .message a, .message b => schemaBeq a b
  | _, _ => false

def MemberTy.beq : MemberTy → MemberTy → Bool
  | .scalar a, .scalar b => a == b
  | .message a, .message b => schemaBeq a b
  | _, _ => false

def schemaBeq : Schema → Schema → Bool
  | [], [] => true
  | (n1, t1) :: r1, (n2, t2) :: r2 =>
      n1 == n2 && FieldTy.beq t1 t2 && schemaBeq r1 r2
  | _, _ => false
end

instance : BEq FieldTy := ⟨FieldTy.beq⟩
instance : BEq ElemTy := ⟨ElemTy.beq⟩
instance : BEq MemberTy := ⟨MemberTy.beq⟩
instance : BEq Schema := ⟨schemaBeq⟩

mutual
theorem FieldTy.beq_eq : ∀ (a b : FieldTy), FieldTy.beq a b = true → a = b
  | .scalar x, .scalar y, h => by
    simp only [FieldTy.beq, beq_iff_eq] at h; rw [h]
  | .message xs, .message ys, h => by
    simp only [FieldTy.beq] at h
    rw [schemaBeq_eq xs ys h]
  | .repeated x, .repeated y, h => by
    simp only [FieldTy.beq] at h
    rw [ElemTy.beq_eq x y h]
  | .optional x, .optional y, h => by
    simp only [FieldTy.beq, beq_iff_eq] at h; rw [h]
  | .oneof g x, .oneof h y, hh => by
    simp only [FieldTy.beq, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨rfl, hxy⟩ := hh
    rw [MemberTy.beq_eq x y hxy]
  | .scalar _, .message _, h => by simp [FieldTy.beq] at h
  | .scalar _, .repeated _, h => by simp [FieldTy.beq] at h
  | .scalar _, .optional _, h => by simp [FieldTy.beq] at h
  | .message _, .scalar _, h => by simp [FieldTy.beq] at h
  | .message _, .repeated _, h => by simp [FieldTy.beq] at h
  | .message _, .optional _, h => by simp [FieldTy.beq] at h
  | .repeated _, .scalar _, h => by simp [FieldTy.beq] at h
  | .repeated _, .message _, h => by simp [FieldTy.beq] at h
  | .repeated _, .optional _, h => by simp [FieldTy.beq] at h
  | .optional _, .scalar _, h => by simp [FieldTy.beq] at h
  | .optional _, .message _, h => by simp [FieldTy.beq] at h
  | .optional _, .repeated _, h => by simp [FieldTy.beq] at h
  | .optional _, .oneof _ _, h => by simp [FieldTy.beq] at h
  | .scalar _, .oneof _ _, h => by simp [FieldTy.beq] at h
  | .message _, .oneof _ _, h => by simp [FieldTy.beq] at h
  | .repeated _, .oneof _ _, h => by simp [FieldTy.beq] at h
  | .oneof _ _, .scalar _, h => by simp [FieldTy.beq] at h
  | .oneof _ _, .message _, h => by simp [FieldTy.beq] at h
  | .oneof _ _, .repeated _, h => by simp [FieldTy.beq] at h
  | .oneof _ _, .optional _, h => by simp [FieldTy.beq] at h

theorem ElemTy.beq_eq : ∀ (a b : ElemTy), ElemTy.beq a b = true → a = b
  | .scalar x, .scalar y, h => by
    simp only [ElemTy.beq, beq_iff_eq] at h; rw [h]
  | .message xs, .message ys, h => by
    simp only [ElemTy.beq] at h
    rw [schemaBeq_eq xs ys h]
  | .scalar _, .message _, h => by simp [ElemTy.beq] at h
  | .message _, .scalar _, h => by simp [ElemTy.beq] at h

theorem MemberTy.beq_eq : ∀ (a b : MemberTy), MemberTy.beq a b = true → a = b
  | .scalar x, .scalar y, h => by
    simp only [MemberTy.beq, beq_iff_eq] at h; rw [h]
  | .message xs, .message ys, h => by
    simp only [MemberTy.beq] at h
    rw [schemaBeq_eq xs ys h]
  | .scalar _, .message _, h => by simp [MemberTy.beq] at h
  | .message _, .scalar _, h => by simp [MemberTy.beq] at h

theorem schemaBeq_eq : ∀ (a b : Schema), schemaBeq a b = true → a = b
  | [], [], _ => rfl
  | (n1, t1) :: r1, (n2, t2) :: r2, h => by
    simp only [schemaBeq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, ht⟩, hr⟩ := h
    rw [hn, FieldTy.beq_eq t1 t2 ht, schemaBeq_eq r1 r2 hr]
  | [], _ :: _, h => by simp [schemaBeq] at h
  | _ :: _, [], h => by simp [schemaBeq] at h
end

mutual
theorem FieldTy.beq_self : ∀ (a : FieldTy), FieldTy.beq a a = true
  | .scalar x => by simp [FieldTy.beq]
  | .message xs => by simp only [FieldTy.beq]; exact schemaBeq_self xs
  | .repeated x => by simp only [FieldTy.beq]; exact ElemTy.beq_self x
  | .optional x => by simp [FieldTy.beq]
  | .oneof g x => by
      simp only [FieldTy.beq, beq_self_eq_true, Bool.true_and]
      exact MemberTy.beq_self x

theorem ElemTy.beq_self : ∀ (a : ElemTy), ElemTy.beq a a = true
  | .scalar x => by simp [ElemTy.beq]
  | .message xs => by simp only [ElemTy.beq]; exact schemaBeq_self xs

theorem MemberTy.beq_self : ∀ (a : MemberTy), MemberTy.beq a a = true
  | .scalar x => by simp [MemberTy.beq]
  | .message xs => by simp only [MemberTy.beq]; exact schemaBeq_self xs

theorem schemaBeq_self : ∀ (s : Schema), schemaBeq s s = true
  | [] => by simp [schemaBeq]
  | (n, t) :: r => by
      simp [schemaBeq, FieldTy.beq_self, schemaBeq_self r]
end

theorem FieldTy.beq_iff {a b : FieldTy} : FieldTy.beq a b = true ↔ a = b :=
  ⟨FieldTy.beq_eq a b, fun h => h ▸ FieldTy.beq_self a⟩

theorem ElemTy.beq_iff {a b : ElemTy} : ElemTy.beq a b = true ↔ a = b :=
  ⟨ElemTy.beq_eq a b, fun h => h ▸ ElemTy.beq_self a⟩

theorem MemberTy.beq_iff {a b : MemberTy} : MemberTy.beq a b = true ↔ a = b :=
  ⟨MemberTy.beq_eq a b, fun h => h ▸ MemberTy.beq_self a⟩

theorem schemaBeq_iff {a b : Schema} : schemaBeq a b = true ↔ a = b :=
  ⟨schemaBeq_eq a b, fun h => h ▸ schemaBeq_self a⟩

instance (a b : FieldTy) : Decidable (a = b) :=
  decidable_of_iff (FieldTy.beq a b = true) FieldTy.beq_iff
instance (a b : ElemTy) : Decidable (a = b) :=
  decidable_of_iff (ElemTy.beq a b = true) ElemTy.beq_iff
instance (a b : MemberTy) : Decidable (a = b) :=
  decidable_of_iff (MemberTy.beq a b = true) MemberTy.beq_iff
instance (a b : Schema) : Decidable (a = b) :=
  decidable_of_iff (schemaBeq a b = true) schemaBeq_iff

end CanonicalProto
