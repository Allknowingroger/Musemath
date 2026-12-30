import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
Non-progress subcases for `g-weighted-data-selection-2-2-3`
(weighted data selection for vector-valued regression;
catalogue window `13/8 ≤ F_weighted(2,2,3) ≤ 11/6 - ε₀`).

Own explicit definitions only: a weighted mean with nonnegative
weights summing to one, its variance factor `∑ wᵢ²`, and the
catalogue constants.  The posed target is untouched: no data
selection rule, regression estimator, or bound on
`F_weighted(2,2,3)` is formalised.
-/

open Finset

namespace WeightedSelectionSubcases

variable {ι : Type*} (s : Finset ι) (w x : ι → ℝ)

/-- Weighted mean of `x` with weights `w` over `s`. -/
def wmean : ℝ := ∑ i ∈ s, w i * x i

theorem wmean_const (c : ℝ) (hw : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, x i = c) : wmean s w x = c := by
  unfold wmean
  calc ∑ i ∈ s, w i * x i = ∑ i ∈ s, w i * c :=
        Finset.sum_congr rfl fun i hi => by rw [hx i hi]
    _ = c := by rw [← Finset.sum_mul, hw, one_mul]

theorem wmean_le_of_le (B : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, x i ≤ B) :
    wmean s w x ≤ B := by
  unfold wmean
  calc ∑ i ∈ s, w i * x i ≤ ∑ i ∈ s, w i * B :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

theorem le_wmean_of_le (A : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, A ≤ x i) :
    A ≤ wmean s w x := by
  unfold wmean
  calc A = ∑ i ∈ s, w i * A := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i ∈ s, w i * x i :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)

/-- Cauchy–Schwarz shadow: the variance factor of weights summing
to one is at least `1 / |s|`, i.e. `1 ≤ |s| * ∑ wᵢ²`.  Uniform
weights are therefore variance-optimal among all weightings. -/
theorem one_le_card_mul_sum_sq (hsum : ∑ i ∈ s, w i = 1) :
    1 ≤ s.card * ∑ i ∈ s, w i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s w (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [hsum] at h
  simpa [mul_comm] using h

/-- Capping every weight by `M` caps the variance factor by `M`. -/
theorem sum_sq_le_of_le (M : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hM : ∀ i ∈ s, w i ≤ M) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i ^ 2 ≤ M := by
  calc ∑ i ∈ s, w i ^ 2 ≤ ∑ i ∈ s, w i * M :=
        Finset.sum_le_sum fun i hi => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hM i hi) (hw i hi)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Uniform weights on a selected subset of size `m` have variance
factor exactly `1 / m`. -/
theorem sum_sq_uniform (m : ℕ) (hm : s.card = m) (hm0 : 0 < m) :
    ∑ _i ∈ s, ((m : ℝ)⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
  rw [Finset.sum_const, hm, nsmul_eq_mul]
  field_simp

/-- Pythagoras for weighted squared error: error about any centre
splits into error about the weighted mean plus the squared
displacement of the centre. -/
theorem weighted_sq_decomp (a : ℝ) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (x i - a) ^ 2
      = (∑ i ∈ s, w i * (x i - wmean s w x) ^ 2)
        + (wmean s w x - a) ^ 2 := by
  set m := wmean s w x with hm
  have hmid : ∑ i ∈ s, w i * (x i - m) = 0 := by
    rw [Finset.sum_congr rfl (g := fun i => w i * x i - w i * m)
      (fun i _ => by ring), Finset.sum_sub_distrib]
    have : ∑ i ∈ s, w i * m = m := by
      rw [← Finset.sum_mul, hsum, one_mul]
    rw [this]
    simp [hm, wmean]
  have hexp : ∀ i ∈ s, w i * (x i - a) ^ 2
      = w i * (x i - m) ^ 2 + 2 * (m - a) * (w i * (x i - m))
        + w i * (m - a) ^ 2 := fun i _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hmid]
  simp [← Finset.sum_mul, hsum]

theorem exists_weight_ne_zero (hsum : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, w i ≠ 0 := by
  by_contra h
  push Not at h
  simp [Finset.sum_congr rfl h] at hsum

theorem constants_window :
    (1 : ℝ) < 13 / 8 ∧ (13 : ℝ) / 8 < 11 / 6
      ∧ (11 : ℝ) / 6 - 13 / 8 = 5 / 24 := by
  norm_num

theorem main_subcase (_hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) :
    1 ≤ s.card * ∑ i ∈ s, w i ^ 2
      ∧ (13 : ℝ) / 8 < 11 / 6 := by
  exact ⟨one_le_card_mul_sum_sq s w hsum, by norm_num⟩

end WeightedSelectionSubcases

open WeightedSelectionSubcases in
#print axioms wmean_const
open WeightedSelectionSubcases in
#print axioms wmean_le_of_le
open WeightedSelectionSubcases in
#print axioms le_wmean_of_le
open WeightedSelectionSubcases in
#print axioms one_le_card_mul_sum_sq
open WeightedSelectionSubcases in
#print axioms sum_sq_le_of_le
open WeightedSelectionSubcases in
#print axioms sum_sq_uniform
open WeightedSelectionSubcases in
#print axioms weighted_sq_decomp
open WeightedSelectionSubcases in
#print axioms exists_weight_ne_zero
open WeightedSelectionSubcases in
#print axioms constants_window
open WeightedSelectionSubcases in
#print axioms main_subcase
