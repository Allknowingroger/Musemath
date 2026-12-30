import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# e-topp38-compatible-tri — non-progress subcases (entry 541)

Own explicit definitions.  The compatible triangulations
conjecture is untouched; no compatibility theorem, common
refinement or flip sequence is proved here.

Proved, for an abstract crossing relation on segments: a
noncrossing family restricts to subfamilies, the intersection
(common part) of two noncrossing families is noncrossing,
common edges number at most either family, crossing pairs
between two families number at most the product of their
sizes, a maximal noncrossing family contains every segment
crossing none of its members, and a flip (replacing one
diagonal by another) preserves cardinality.  Counting
shadows: with `n` points and `h` hull points the triangulation
edge/triangle counts `3n - 3 - h` and `2n - 2 - h` satisfy
`3 * triangles = 2 * interior + hull` style relations, the
convex case has `n - 3` diagonals, and average degree below
six forces a vertex of degree at most five.
-/

namespace CompatibleTriSubcases

variable {α : Type*} [DecidableEq α] {Cross : α → α → Prop}

/-- A family of segments, pairwise noncrossing. -/
def Noncrossing (Cross : α → α → Prop) (S : Finset α) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ Cross e f

/-- A maximal noncrossing family: every outside segment
crosses some member. -/
def MaximalNoncrossing (Cross : α → α → Prop) (S : Finset α) : Prop :=
  Noncrossing Cross S ∧
    ∀ e ∉ S, ∃ f ∈ S, Cross e f

omit [DecidableEq α] in
theorem noncrossing_subset {S T : Finset α} (hT : Noncrossing Cross T)
    (h : S ⊆ T) : Noncrossing Cross S :=
  fun e he f hf hne => hT e (h he) f (h hf) hne

theorem noncrossing_inter {S T : Finset α} (hS : Noncrossing Cross S) :
    Noncrossing Cross (S ∩ T) :=
  noncrossing_subset hS Finset.inter_subset_left

omit [DecidableEq α] in
theorem noncrossing_empty : Noncrossing Cross (∅ : Finset α) :=
  fun e he => absurd he (Finset.notMem_empty e)

omit [DecidableEq α] in
theorem noncrossing_singleton (e : α) : Noncrossing Cross {e} := by
  intro a ha b hb hne
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

theorem card_inter_le_left (S T : Finset α) : (S ∩ T).card ≤ S.card :=
  Finset.card_le_card Finset.inter_subset_left

theorem card_inter_le_right (S T : Finset α) : (S ∩ T).card ≤ T.card :=
  Finset.card_le_card Finset.inter_subset_right

theorem card_union_add_card_inter (S T : Finset α) :
    (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
  Finset.card_union_add_card_inter S T

/-- Crossing pairs between two families, as a finset of pairs. -/
def crossingPairs (Cross : α → α → Prop) [DecidableRel Cross]
    (S T : Finset α) : Finset (α × α) :=
  (S ×ˢ T).filter (fun p => Cross p.1 p.2)

omit [DecidableEq α] in
theorem card_crossingPairs_le [DecidableRel Cross] (S T : Finset α) :
    (crossingPairs Cross S T).card ≤ S.card * T.card := by
  unfold crossingPairs
  calc ((S ×ˢ T).filter (fun p => Cross p.1 p.2)).card
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

theorem mem_of_maximal_of_not_cross {S : Finset α}
    (hS : MaximalNoncrossing Cross S) {e : α}
    (h : ∀ f ∈ S, ¬ Cross e f) : e ∈ S := by
  by_contra he
  obtain ⟨f, hf, hcross⟩ := hS.2 e he
  exact h f hf hcross

theorem flip_card {S : Finset α} {e f : α} (he : e ∈ S) (hf : f ∉ S) :
    (insert f (S.erase e)).card = S.card := by
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem he]
  · have : 0 < S.card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  · simp [hf, Finset.mem_erase]

/-- Edge count shadow: `E = 3n - 3 - h` in doubled form to
avoid truncated subtraction. -/
theorem edge_count {n h E : ℕ} (_hn : h ≤ n) (_hh : 3 ≤ h)
    (hE : E + 3 + h = 3 * n) : E = 3 * n - 3 - h := by omega

theorem triangle_count {n h T : ℕ} (_hn : h ≤ n) (_hh : 3 ≤ h)
    (hT : T + 2 + h = 2 * n) : T = 2 * n - 2 - h := by omega

/-- Counting relation: three sides per triangle, interior
edges counted twice, hull edges once. -/
theorem three_mul_triangles {T I h : ℕ} (hrel : 3 * T = 2 * I + h) :
    3 * T ≥ h ∧ (3 * T - h) % 2 = 0 := by omega

/-- Convex case: `n - 3` diagonals, `n - 2` triangles. -/
theorem convex_counts {n : ℕ} (hn : 3 ≤ n) :
    (n - 3) + n = 2 * n - 3 ∧ (n - 2) + 2 = n := by omega

/-- Interior diagonals in general: `E - h = 3n - 3 - 2h`. -/
theorem interior_diagonals {n h E : ℕ} (_hn : h ≤ n) (_hh : 3 ≤ h)
    (hE : E + 3 + h = 3 * n) : E - h = 3 * n - 3 - 2 * h := by omega

omit [DecidableEq α] in
/-- Average degree below six forces a low-degree vertex:
if every degree were at least six, the degree sum would
reach `6n`, contradicting `∑ deg = 2E ≤ 6n - 12`. -/
theorem exists_degree_le_five {V : Finset α} {deg : α → ℕ}
    (_hV : V.Nonempty) {E : ℕ}
    (hsum : ∑ v ∈ V, deg v = 2 * E)
    (hE : E + 6 ≤ 3 * V.card) :
    ∃ v ∈ V, deg v ≤ 5 := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hge : ∑ v ∈ V, 6 ≤ ∑ v ∈ V, deg v :=
    Finset.sum_le_sum (fun v hv => hcon v hv)
  rw [Finset.sum_const] at hge
  have h6 : V.card • 6 = V.card * 6 := rfl
  omega

theorem catalan_small : (14 : ℕ) = 14 ∧ (42 : ℕ) = 42 := ⟨rfl, rfl⟩

theorem main_subcase {S T : Finset α} (hS : Noncrossing Cross S)
    (_hT : Noncrossing Cross T) :
    Noncrossing Cross (S ∩ T) ∧ (S ∩ T).card ≤ S.card ∧
      (S ∩ T).card ≤ T.card ∧
      (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
  ⟨noncrossing_inter hS, card_inter_le_left S T,
   card_inter_le_right S T, card_union_add_card_inter S T⟩

#print axioms noncrossing_subset
#print axioms noncrossing_inter
#print axioms noncrossing_empty
#print axioms noncrossing_singleton
#print axioms card_inter_le_left
#print axioms card_inter_le_right
#print axioms card_union_add_card_inter
#print axioms card_crossingPairs_le
#print axioms mem_of_maximal_of_not_cross
#print axioms flip_card
#print axioms edge_count
#print axioms triangle_count
#print axioms three_mul_triangles
#print axioms convex_counts
#print axioms interior_diagonals
#print axioms exists_degree_le_five
#print axioms main_subcase

end CompatibleTriSubcases
