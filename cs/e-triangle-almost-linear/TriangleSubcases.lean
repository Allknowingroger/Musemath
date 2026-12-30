import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `e-triangle-almost-linear`
(triangle detection in `(n+m)^{1+o(1)}` time; catalogue known
`O(m^{2ω/(ω+1)}) ≈ m^{1.41}`, sparse barrier `m^{4/3}`-type).

Own explicit definitions only: a symmetric irreflexive adjacency
relation, triangles, common neighbours, degrees and an abstract
orientation outdegree bound.  The posed target is untouched: no
algorithm, running-time bound, or lower bound is formalised.
-/

open Finset

namespace TriangleSubcases

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
/-- A triangle: three pairwise adjacent vertices. -/
def Triangle (a b c : V) : Prop := adj a b ∧ adj b c ∧ adj a c

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem triangle_ne (hirr : ∀ u, ¬ adj u u) (a b c : V) (h : Triangle adj a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨fun e => hirr a (e ▸ h.1), fun e => hirr b (e ▸ h.2.1),
    fun e => hirr a (e ▸ h.2.2)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem triangle_perm (hsymm : ∀ u v, adj u v → adj v u) (a b c : V) (h : Triangle adj a b c) :
    Triangle adj b c a :=
  ⟨h.2.1, hsymm a c h.2.2, hsymm a b h.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem exists_triangle_iff_common :
    (∃ a b c, Triangle adj a b c) ↔
      ∃ a b, adj a b ∧ ∃ c, adj a c ∧ adj b c := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    exact ⟨a, b, hab, c, hac, hbc⟩
  · rintro ⟨a, b, hab, c, hac, hbc⟩
    exact ⟨a, b, c, hab, hbc, hac⟩

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
theorem no_triangle_iff :
    (∀ a b c, ¬ Triangle adj a b c) ↔
      ∀ a b, adj a b → ∀ c, ¬ (adj a c ∧ adj b c) := by
  constructor
  · intro h a b hab c hc
    exact h a b c ⟨hab, hc.2, hc.1⟩
  · intro h a b c ht
    exact h a b ht.1 c ⟨ht.2.2, ht.2.1⟩

/-- Neighbourhood of a vertex. -/
def neigh (a : V) : Finset V := Finset.univ.filter (adj a ·)

omit [DecidableEq V] in
theorem mem_neigh (a b : V) : b ∈ neigh adj a ↔ adj a b := by
  simp [neigh]

omit [DecidableEq V] in
theorem not_mem_neigh_self (hirr : ∀ u, ¬ adj u u) (a : V) : a ∉ neigh adj a := by
  simp [neigh, hirr a]

/-- Degree of a vertex. -/
def degree (a : V) : ℕ := (neigh adj a).card

theorem degree_le (hirr : ∀ u, ¬ adj u u) (a : V) : degree adj a ≤ Fintype.card V - 1 := by
  have h : neigh adj a ⊆ Finset.univ.erase a := by
    intro b hb
    simp only [mem_erase, mem_univ, and_true]
    exact fun e => not_mem_neigh_self adj hirr a (e ▸ hb)
  calc degree adj a ≤ (Finset.univ.erase a).card := card_le_card h
    _ = Fintype.card V - 1 := by simp

omit [DecidableEq V] in
theorem sum_degree_eq_ordered :
    ∑ a, degree adj a = (Finset.univ.sigma (neigh adj)).card := by
  simp [degree, Finset.card_sigma]

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
/-- A proper two-colouring excludes triangles. -/
theorem no_triangle_of_two_colour (col : V → Bool)
    (hcol : ∀ u v, adj u v → col u ≠ col v) (a b c : V) :
    ¬ Triangle adj a b c := by
  rintro ⟨hab, hbc, hac⟩
  have h1 := hcol a b hab
  have h2 := hcol b c hbc
  have h3 := hcol a c hac
  cases hca : col a <;> cases hcb : col b <;> cases hcc : col c <;>
    simp_all

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
/-- In a complete graph any three distinct vertices form a triangle. -/
theorem triangle_of_complete (hcomp : ∀ u v, u ≠ v → adj u v)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Triangle adj a b c :=
  ⟨hcomp a b hab, hcomp b c hbc, hcomp a c hac⟩

omit [DecidableEq V] in
/-- Orientation pair-check shadow: if every outdegree is at most
`D`, the sum of squared outdegrees (the pair-check scale) is at
most `D` times the sum of outdegrees. -/
theorem sum_sq_le_of_le (out : V → ℕ) (D : ℕ)
    (hD : ∀ a, out a ≤ D) :
    ∑ a, out a ^ 2 ≤ D * ∑ a, out a := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc out a ^ 2 = out a * out a := by ring
    _ ≤ D * out a := Nat.mul_le_mul_right _ (hD a)

/-- Checking all unordered pairs of out-neighbours costs at most
the square of the outdegree. -/
theorem choose_two_le_sq (d : ℕ) : d.choose 2 ≤ d ^ 2 := by
  cases d with
  | zero => simp
  | succ n =>
    rw [Nat.choose_two_right]
    apply Nat.div_le_of_le_mul
    simp only [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le n]

theorem constants_window : (1 : ℚ) < 4 / 3 ∧ (4 : ℚ) / 3 < 141 / 100 ∧
    (141 : ℚ) / 100 < 3 / 2 := by norm_num

theorem main_subcase (hirr : ∀ u, ¬ adj u u) (a b c : V) (h : Triangle adj a b c) :
    a ≠ b ∧ (∃ x y, adj x y ∧ ∃ z, adj x z ∧ adj y z) ∧
      degree adj a ≤ Fintype.card V - 1 ∧ (1 : ℚ) < 4 / 3 :=
  ⟨(triangle_ne adj hirr a b c h).1,
    (exists_triangle_iff_common adj).mp ⟨a, b, c, h⟩,
    degree_le adj hirr a, by norm_num⟩

end TriangleSubcases

#print axioms TriangleSubcases.triangle_ne
#print axioms TriangleSubcases.triangle_perm
#print axioms TriangleSubcases.exists_triangle_iff_common
#print axioms TriangleSubcases.no_triangle_iff
#print axioms TriangleSubcases.mem_neigh
#print axioms TriangleSubcases.not_mem_neigh_self
#print axioms TriangleSubcases.degree_le
#print axioms TriangleSubcases.sum_degree_eq_ordered
#print axioms TriangleSubcases.no_triangle_of_two_colour
#print axioms TriangleSubcases.triangle_of_complete
#print axioms TriangleSubcases.sum_sq_le_of_le
#print axioms TriangleSubcases.choose_two_le_sq
#print axioms TriangleSubcases.constants_window
#print axioms TriangleSubcases.main_subcase
