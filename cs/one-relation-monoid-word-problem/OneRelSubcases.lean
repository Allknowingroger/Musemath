import Mathlib.Tactic

/-!
# One-relation monoid word problem — subcases

Own explicit definitions.  Explicitly non-progress: whether the
word problem for every one-relation monoid `⟨A | u = v⟩` is
decidable is untouched.  We model one replacement step (replace a
factor `u` by `v` or `v` by `u`) and equality as its equivalence
closure, and prove: equality is an equivalence and a congruence for
concatenation in context; `u` and `v` are equal in context; when
`|u| = |v|` every step and hence equality preserves length (so the
search space at fixed length over a finite alphabet is finite);
when the letter counts of `u` and `v` agree, equality preserves
letter counts; directed `u → v` rewriting with `|v| ≤ |u|` never
increases length; and the degenerate relation `u = u` identifies
nothing.
-/

namespace OneRel

variable {α : Type*} (u v : List α)

/-- One replacement step for the relation `u = v`. -/
def Step (s t : List α) : Prop :=
  ∃ a b : List α,
    (s = a ++ u ++ b ∧ t = a ++ v ++ b) ∨
    (s = a ++ v ++ b ∧ t = a ++ u ++ b)

/-- Equality in the one-relation monoid: equivalence closure. -/
def Eqv (s t : List α) : Prop := Relation.EqvGen (Step u v) s t

theorem step_symm {s t : List α} (h : Step u v s t) : Step u v t s := by
  obtain ⟨a, b, h | h⟩ := h
  · exact ⟨a, b, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨a, b, Or.inl ⟨h.2, h.1⟩⟩

theorem eqv_refl (s : List α) : Eqv u v s s := Relation.EqvGen.refl s

theorem eqv_symm {s t : List α} (h : Eqv u v s t) : Eqv u v t s :=
  Relation.EqvGen.symm s t h

theorem eqv_trans {s t w : List α} (h₁ : Eqv u v s t)
    (h₂ : Eqv u v t w) : Eqv u v s w :=
  Relation.EqvGen.trans s t w h₁ h₂

theorem eqv_of_step {s t : List α} (h : Step u v s t) : Eqv u v s t :=
  Relation.EqvGen.rel s t h

theorem eqv_u_v : Eqv u v u v :=
  eqv_of_step u v ⟨[], [], Or.inl ⟨by simp, by simp⟩⟩

theorem step_context {s t : List α} (h : Step u v s t)
    (a b : List α) : Step u v (a ++ s ++ b) (a ++ t ++ b) := by
  obtain ⟨x, y, h | h⟩ := h
  · refine ⟨a ++ x, y ++ b, Or.inl ⟨?_, ?_⟩⟩ <;> simp [h.1, h.2, List.append_assoc]
  · refine ⟨a ++ x, y ++ b, Or.inr ⟨?_, ?_⟩⟩ <;> simp [h.1, h.2, List.append_assoc]

theorem eqv_context {s t : List α} (h : Eqv u v s t)
    (a b : List α) : Eqv u v (a ++ s ++ b) (a ++ t ++ b) := by
  induction h with
  | rel x y hxy => exact eqv_of_step u v (step_context u v hxy a b)
  | refl x => exact eqv_refl u v _
  | symm x y _ ih => exact eqv_symm u v ih
  | trans x y z _ _ ih₁ ih₂ => exact eqv_trans u v ih₁ ih₂

theorem eqv_append {s t s' t' : List α} (h : Eqv u v s t)
    (h' : Eqv u v s' t') : Eqv u v (s ++ s') (t ++ t') := by
  have h₁ := eqv_context u v h [] s'
  have h₂ := eqv_context u v h' t []
  simp only [List.nil_append, List.append_nil] at h₁ h₂
  exact eqv_trans u v h₁ h₂

theorem length_eq_of_step (huv : u.length = v.length)
    {s t : List α} (h : Step u v s t) : s.length = t.length := by
  obtain ⟨a, b, h | h⟩ := h <;> simp [h.1, h.2, huv]

theorem length_eq_of_eqv (huv : u.length = v.length)
    {s t : List α} (h : Eqv u v s t) : s.length = t.length := by
  induction h with
  | rel x y hxy => exact length_eq_of_step u v huv hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem count_eq_of_step [DecidableEq α] (c : α)
    (huv : u.count c = v.count c)
    {s t : List α} (h : Step u v s t) : s.count c = t.count c := by
  obtain ⟨a, b, h | h⟩ := h <;> simp [h.1, h.2, huv, List.count_append]

theorem count_eq_of_eqv [DecidableEq α] (c : α)
    (huv : u.count c = v.count c)
    {s t : List α} (h : Eqv u v s t) : s.count c = t.count c := by
  induction h with
  | rel x y hxy => exact count_eq_of_step u v c huv hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Directed rewriting `u → v` only. -/
def DStep (s t : List α) : Prop :=
  ∃ a b : List α, s = a ++ u ++ b ∧ t = a ++ v ++ b

theorem length_le_of_dstep (huv : v.length ≤ u.length)
    {s t : List α} (h : DStep u v s t) : t.length ≤ s.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem length_le_of_dstep_star (huv : v.length ≤ u.length)
    {s t : List α} (h : Relation.ReflTransGen (DStep u v) s t) :
    t.length ≤ s.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (length_le_of_dstep u v huv hstep) ih

theorem eq_of_step_self {s t : List α} (h : Step u u s t) : s = t := by
  obtain ⟨a, b, h | h⟩ := h <;> rw [h.1, h.2]

theorem eq_of_eqv_self {s t : List α} (h : Eqv u u s t) : s = t := by
  induction h with
  | rel x y hxy => exact eq_of_step_self u hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem main_subcase :
    Eqv u v u v ∧
    (∀ s t a b : List α, Eqv u v s t →
      Eqv u v (a ++ s ++ b) (a ++ t ++ b)) ∧
    (u.length = v.length → ∀ s t : List α, Eqv u v s t →
      s.length = t.length) ∧
    (∀ _s _t : List α, Eqv u u _s _t → _s = _t) :=
  ⟨eqv_u_v u v, fun _s _t a b h => eqv_context u v h a b,
   fun huv _s _t h => length_eq_of_eqv u v huv h,
   fun _s _t h => eq_of_eqv_self u h⟩

#print axioms step_symm
#print axioms eqv_context
#print axioms eqv_append
#print axioms length_eq_of_eqv
#print axioms count_eq_of_eqv
#print axioms length_le_of_dstep_star
#print axioms eq_of_eqv_self
#print axioms main_subcase

end OneRel
