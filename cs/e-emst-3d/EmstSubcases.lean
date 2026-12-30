import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Basic

/-!
Non-progress subcases for `e-emst-3d`
(exact Euclidean MST in near-linear time in dimension `d ≥ 3`;
catalogue known roughly `n^{4/3}` polylog in `ℝ³`,
`n^{2-2/(⌈d/2⌉+1)+ε}` in higher dimensions).

Own explicit definitions only: an abstract edge weight on a finite
edge set, the exchange/cut-property shadows, existence of a minimum
over a finite nonempty family of candidate trees, a diameter weight
bound, complete-graph pair counting, metric distance basics, and
the one-dimensional gap telescoping identity.  The posed target is
untouched: no near-linear algorithm, candidate-edge construction, or
lower bound is formalised.
-/

open Finset

namespace EmstSubcases

/-- Total weight of a finite edge set under an abstract weight. -/
def weight {E : Type*} (w : E → ℝ) (T : Finset E) : ℝ := ∑ e ∈ T, w e

theorem weight_empty {E : Type*} (w : E → ℝ) : weight w ∅ = 0 := by
  simp [weight]

theorem weight_singleton {E : Type*} (w : E → ℝ) (e : E) :
    weight w {e} = w e := by simp [weight]

theorem weight_nonneg {E : Type*} (w : E → ℝ) (T : Finset E)
    (hw : ∀ e ∈ T, 0 ≤ w e) : 0 ≤ weight w T :=
  Finset.sum_nonneg hw

/-- Exchange step (cut/cycle property shadow): replacing an edge `f`
by a no-heavier edge `e ∉ T` does not increase total weight. -/
theorem weight_exchange_le {E : Type*} [DecidableEq E] (w : E → ℝ)
    (T : Finset E) {e f : E} (he : e ∉ T) (hf : f ∈ T) (h : w e ≤ w f) :
    weight w (insert e (T.erase f)) ≤ weight w T := by
  have h1 : weight w (insert e (T.erase f)) = w e + weight w (T.erase f) := by
    rw [weight, Finset.sum_insert (by simp [he, Ne.symm (ne_of_mem_of_not_mem hf he)])]
    rfl
  have h2 : weight w T = w f + weight w (T.erase f) := by
    rw [weight, ← Finset.sum_erase_add _ _ hf]; simp [weight, add_comm]
  rw [h1, h2]; linarith

/-- Prim step shadow: a minimum-weight crossing edge exists whenever
the finite set of crossing edges is nonempty. -/
theorem exists_min_crossing {E : Type*} (w : E → ℝ) (C : Finset E)
    (hC : C.Nonempty) : ∃ e ∈ C, ∀ f ∈ C, w e ≤ w f := by
  obtain ⟨e, he, hmin⟩ := C.exists_min_image w hC
  exact ⟨e, he, hmin⟩

/-- A minimum-weight candidate tree exists in any finite nonempty
family, and its weight is at most every candidate's weight. -/
theorem exists_mst {E : Type*} (w : E → ℝ) (𝒯 : Finset (Finset E))
    (h𝒯 : 𝒯.Nonempty) :
    ∃ T ∈ 𝒯, ∀ S ∈ 𝒯, weight w T ≤ weight w S := by
  obtain ⟨T, hT, hmin⟩ := 𝒯.exists_min_image (weight w) h𝒯
  exact ⟨T, hT, hmin⟩

/-- Diameter bound: a tree-like edge set with `n - 1` edges, each of
weight at most `D`, has total weight at most `(n - 1) * D`. -/
theorem weight_le_card_mul {E : Type*} (w : E → ℝ) (T : Finset E) (D : ℝ)
    (hD : ∀ e ∈ T, w e ≤ D) : weight w T ≤ T.card * D := by
  calc weight w T ≤ ∑ _e ∈ T, D := Finset.sum_le_sum hD
    _ = T.card * D := by rw [Finset.sum_const, nsmul_eq_mul]

theorem weight_le_pred_mul {E : Type*} (w : E → ℝ) (T : Finset E)
    (n : ℕ) (D : ℝ) (hcard : T.card = n - 1) (hD : ∀ e ∈ T, w e ≤ D) :
    weight w T ≤ (n - 1 : ℕ) * D := by
  have h := weight_le_card_mul w T D hD
  rwa [hcard] at h

/-- Scaling all weights by a nonnegative factor scales total weight. -/
theorem weight_smul {E : Type*} (c : ℝ) (w : E → ℝ) (T : Finset E) :
    weight (fun e => c * w e) T = c * weight w T := by
  rw [weight, weight, Finset.mul_sum]

/-- Complete-graph pair count: the brute-force candidate set has
`n.choose 2` edges, quadratic rather than near-linear in `n`. -/
theorem card_pairs {V : Type*} [Fintype V] :
    ((Finset.univ : Finset V).powersetCard 2).card = (Fintype.card V).choose 2 := by
  rw [Finset.card_powersetCard, Finset.card_univ]

theorem choose_two_eq (n : ℕ) : n.choose 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

/-- Metric basics for Euclidean points, in abstract metric form. -/
theorem dist_self_eq {α : Type*} [MetricSpace α] (x : α) : dist x x = 0 :=
  dist_self x

theorem dist_symm {α : Type*} [MetricSpace α] (x y : α) :
    dist x y = dist y x := dist_comm x y

theorem dist_triangle' {α : Type*} [MetricSpace α] (x y z : α) :
    dist x z ≤ dist x y + dist y z := dist_triangle x y z

theorem dist_nonneg' {α : Type*} [MetricSpace α] (x y : α) :
    0 ≤ dist x y := dist_nonneg

/-- Translation invariance of distance in a normed group: the point
set may be shifted without changing any edge weight. -/
theorem dist_translate {α : Type*} [SeminormedAddCommGroup α]
    (x y a : α) : dist (x + a) (y + a) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel_nf

/-- One-dimensional shadow: consecutive gaps of sorted points
telescope to the total spread, the exact 1-D MST weight. -/
theorem gaps_telescope (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (x (i + 1) - x i) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]; ring

theorem gaps_nonneg_of_mono {x : ℕ → ℝ} (hx : Monotone x) (n : ℕ) :
    ∀ i ∈ Finset.range n, 0 ≤ x (i + 1) - x i := by
  intro i _
  have h := hx (Nat.le_succ i)
  linarith

/-- Unit-edge grid shadow: `n - 1` unit edges have total weight
`n - 1` (as in the `4 × 4 × 4` grid probe, weight `63`). -/
theorem weight_unit {E : Type*} (T : Finset E) :
    weight (fun _ => (1 : ℝ)) T = T.card := by
  simp [weight]

/-- Near-linear scale arithmetic: `n log n` candidate edges would be
$o(n^2)$; here only the elementary bound `n ≤ n^2` for `n ≥ 1` and
the complete-graph count exceeding `n` for `n ≥ 4` are recorded. -/
theorem complete_edges_gt (n : ℕ) (hn : 4 ≤ n) : n < n.choose 2 := by
  rw [Nat.choose_two_right]
  have h1 : n * 3 ≤ n * (n - 1) := by
    apply Nat.mul_le_mul_left; omega
  omega

theorem main_subcase {E : Type*} [DecidableEq E] (w : E → ℝ)
    (𝒯 : Finset (Finset E)) (h𝒯 : 𝒯.Nonempty) (D : ℝ)
    (hD : ∀ T ∈ 𝒯, ∀ e ∈ T, w e ≤ D) :
    ∃ T ∈ 𝒯, (∀ S ∈ 𝒯, weight w T ≤ weight w S) ∧
      weight w T ≤ T.card * D := by
  obtain ⟨T, hT, hmin⟩ := exists_mst w 𝒯 h𝒯
  exact ⟨T, hT, hmin, weight_le_card_mul w T D (hD T hT)⟩

#print axioms weight_empty
#print axioms weight_singleton
#print axioms weight_nonneg
#print axioms weight_exchange_le
#print axioms exists_min_crossing
#print axioms exists_mst
#print axioms weight_le_card_mul
#print axioms weight_le_pred_mul
#print axioms weight_smul
#print axioms card_pairs
#print axioms choose_two_eq
#print axioms dist_self_eq
#print axioms dist_symm
#print axioms dist_triangle'
#print axioms dist_nonneg'
#print axioms dist_translate
#print axioms gaps_telescope
#print axioms gaps_nonneg_of_mono
#print axioms weight_unit
#print axioms complete_edges_gt
#print axioms main_subcase

end EmstSubcases
