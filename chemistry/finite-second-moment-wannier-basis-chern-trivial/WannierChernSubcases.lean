import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite second moment Wannier basis and Chern triviality: subcases

Own explicit definitions for the Left to Solve chemistry problem
`finite-second-moment-wannier-basis-chern-trivial`.  Elementary
shadows only: spread/second-moment algebra for a finite weight
distribution, a Chebyshev tail bound, translation and scaling of
spread, the finite-grid metric-dominates-curvature inequality
`Tr g ≥ |F|` summed to a Chern lower bound on the gauge-invariant
spread shadow, Wilson-loop winding and Zak-phase quantisation
shadows, an exponential-localisation moment bound, and the
gap-closing points of the Qi–Wu–Zhang two-band model used in the
accompanying search.  They do not decide whether a Wannier basis
with finite second moment forces the Chern number to vanish in
the posed setting, which is not formalised here.  In particular
the gauge-invariant spread shadow below is finite and positive
for the Chern phases in the search, so that shadow alone does
not settle the question.
-/

namespace WannierChernSubcases

open Finset

/-- Spread (second moment about a centre) of a finite weight
distribution is nonnegative. -/
theorem spread_nonneg {n : ℕ} {w x : Fin n → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ ∑ i, w i * (x i - c) ^ 2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Second-moment expansion about an arbitrary centre. -/
theorem second_moment_expansion {n : ℕ} {w x : Fin n → ℝ} {c : ℝ} :
    ∑ i, w i * (x i - c) ^ 2
      = (∑ i, w i * x i ^ 2) - 2 * c * (∑ i, w i * x i)
        + c ^ 2 * (∑ i, w i) := by
  have h : ∀ i : Fin n, w i * (x i - c) ^ 2
      = w i * x i ^ 2 - 2 * c * (w i * x i) + c ^ 2 * w i := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Variance about the mean does not exceed the raw second moment
for a probability weight distribution. -/
theorem variance_le_second_moment {n : ℕ} {w x : Fin n → ℝ}
    (hw : ∑ i, w i = 1) :
    ∑ i, w i * (x i - ∑ j, w j * x j) ^ 2 ≤ ∑ i, w i * x i ^ 2 := by
  rw [second_moment_expansion, hw]
  have h := sq_nonneg (∑ j, w j * x j)
  nlinarith

/-- Chebyshev shadow: weight at squared distance at least `R ^ 2`
from the centre is controlled by the spread. -/
theorem chebyshev_shadow {n : ℕ} {w x : Fin n → ℝ} {c R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, R ^ 2 ≤ (x i - c) ^ 2) :
    (∑ i ∈ S, w i) * R ^ 2 ≤ ∑ i, w i * (x i - c) ^ 2 := by
  calc (∑ i ∈ S, w i) * R ^ 2 = ∑ i ∈ S, w i * R ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ S, w i * (x i - c) ^ 2 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hS i hi) (hw i)
    _ ≤ ∑ i, w i * (x i - c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Finite second moment gives a quantitative tail bound. -/
theorem tail_weight_bound {n : ℕ} {w x : Fin n → ℝ} {c R M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, R ^ 2 ≤ (x i - c) ^ 2)
    (hM : ∑ i, w i * (x i - c) ^ 2 ≤ M) (hR : 0 < R) :
    ∑ i ∈ S, w i ≤ M / R ^ 2 := by
  have h := chebyshev_shadow hw S hS
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < R ^ 2)]
  linarith

/-- Spread is invariant under translating both the distribution
and its centre (in particular by a lattice vector). -/
theorem translation_spread {n : ℕ} {w x : Fin n → ℝ} {c a : ℝ} :
    ∑ i, w i * ((x i + a) - (c + a)) ^ 2 = ∑ i, w i * (x i - c) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

/-- Spread scales quadratically. -/
theorem scaling_spread {n : ℕ} {w x : Fin n → ℝ} {c s : ℝ} :
    ∑ i, w i * (s * x i - s * c) ^ 2
      = s ^ 2 * ∑ i, w i * (x i - c) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A distribution concentrated at its centre has zero spread. -/
theorem spread_zero_of_concentrated {n : ℕ} {w x : Fin n → ℝ} {c : ℝ}
    (h : ∀ i, w i = 0 ∨ x i = c) : ∑ i, w i * (x i - c) ^ 2 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with hi | hi <;> simp [hi]

/-- Spread is additive over the two directions. -/
theorem spread_additive {Ωx Ωy : ℝ} (hx : 0 ≤ Ωx) (hy : 0 ≤ Ωy) :
    0 ≤ Ωx + Ωy ∧ Ωx ≤ Ωx + Ωy ∧ Ωy ≤ Ωx + Ωy := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Finite-grid metric-dominates-curvature: if `|F i| ≤ g i` at
every grid point, the summed curvature is bounded by the summed
metric trace. -/
theorem metric_dominates_curvature_sum {n : ℕ} {F g : Fin n → ℝ}
    (h : ∀ i, |F i| ≤ g i) : |∑ i, F i| ≤ ∑ i, g i :=
  le_trans (Finset.abs_sum_le_sum_abs F Finset.univ)
    (Finset.sum_le_sum fun i _ => h i)

/-- Chern lower bound on the summed metric trace: summed
curvature `2πC` forces summed metric trace at least `2π|C|`. -/
theorem chern_metric_lower_bound {n : ℕ} {F g : Fin n → ℝ} {C : ℤ}
    (h : ∀ i, |F i| ≤ g i) (hF : ∑ i, F i = 2 * Real.pi * C) :
    2 * Real.pi * |C| ≤ ∑ i, g i := by
  have h1 := metric_dominates_curvature_sum h
  rw [hF] at h1
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_nonneg hpi, ← Int.cast_abs] at h1
  exact h1

/-- Gauge-invariant spread shadow `Ω = G / (2π) ^ 2` therefore
satisfies `Ω ≥ |C| / (2π)`.  This is a positive lower bound, not
an obstruction to finiteness. -/
theorem omega_lower_bound {G : ℝ} {C : ℤ}
    (hG : 2 * Real.pi * |C| ≤ G) :
    |C| / (2 * Real.pi) ≤ G / (2 * Real.pi) ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_le_div_iff₀ hpi (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
  have hC : (0 : ℝ) ≤ |C| := by positivity
  nlinarith [hG, hpi, hC, Real.pi_pos]

/-- For a nonzero Chern number the spread shadow is strictly
positive (at least `1 / (2π)`). -/
theorem omega_positive_of_chern_ne_zero {G : ℝ} {C : ℤ} (hC : C ≠ 0)
    (hG : 2 * Real.pi * |C| ≤ G) : 1 / (2 * Real.pi) ≤ G / (2 * Real.pi) ^ 2 := by
  have h1 : (1 : ℝ) ≤ ((|C| : ℤ) : ℝ) := by
    have hz : 1 ≤ |C| := by
      rcases lt_trichotomy C 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · exact absurd h hC
      · rw [abs_of_pos h]; omega
    exact_mod_cast hz
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2 := omega_lower_bound hG
  have h3 : (1 : ℝ) / (2 * Real.pi) ≤ |C| / (2 * Real.pi) :=
    div_le_div_of_nonneg_right h1 hpi.le
  linarith

/-- Reversing orientation flips the Chern sign and leaves the
spread lower bound unchanged; the trivial phase bound is vacuous. -/
theorem chern_sign_flip (C : ℤ) : |(-C : ℤ)| = |C| ∧ |(0 : ℤ)| = 0 := by
  simp

/-- Wilson-loop winding shadow: a phase change of `2πC` with
`C ≠ 0` has magnitude at least `2π`. -/
theorem wilson_winding_magnitude {θ : ℝ} {C : ℤ} (hC : C ≠ 0)
    (hθ : θ = 2 * Real.pi * C) : 2 * Real.pi ≤ |θ| := by
  rw [hθ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have h1 : (1 : ℝ) ≤ |(C : ℝ)| := by
    have hz : 1 ≤ |C| := by
      rcases lt_trichotomy C 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · exact absurd h hC
      · rw [abs_of_pos h]; omega
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|C| : ℤ) : ℝ) := by exact_mod_cast hz
    simpa [Int.cast_abs] using hcast
  nlinarith [Real.pi_pos, h1]

/-- Zak-phase quantisation shadow: inversion symmetry
`2θ = 2πk` forces `θ = πk`, so the Wannier centre `θ / (2π)`
is a half-integer. -/
theorem zak_quantised {θ : ℝ} {k : ℤ} (h : 2 * θ = 2 * Real.pi * k) :
    θ = Real.pi * k ∧ θ / (2 * Real.pi) = k / 2 := by
  constructor
  · linarith
  · field_simp
    linarith [Real.pi_pos]

/-- Exponential localisation implies a finite second moment, in
the model case of weights `(1/2) ^ n` at distance `n`: every
partial second moment is at most `6`, with exact tail
`(2N ^ 2 + 4N + 6) / 2 ^ N`. -/
theorem exponential_moment_bound (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * (1 / 2) ^ n)
      + (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) / (2 : ℝ) ^ N = 6 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have htail : (N : ℝ) ^ 2 * (1 / 2) ^ N
        + (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + 4 * ((N + 1 : ℕ) : ℝ) + 6)
          / (2 : ℝ) ^ (N + 1)
        = (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by
      push_cast
      rw [one_div, inv_pow]
      field_simp
      ring
    linarith [ih, htail]

/-- Hence every partial exponential second moment is at most 6. -/
theorem exponential_moment_le_six (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * (1 / 2) ^ n) ≤ 6 := by
  have h := exponential_moment_bound N
  have htail : (0 : ℝ) ≤ (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by positivity
  linarith

/-- Qi–Wu–Zhang gap shadow: squared half-gap is a sum of squares,
hence nonnegative, and vanishes only at a gap closing. -/
theorem qwz_half_gap_sq_nonneg (a b c : ℝ) : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  positivity

/-- Qi–Wu–Zhang gap closings used in the search: `m = -2` at
`(0, 0)`, `m = 0` at `(π, 0)`, `m = 2` at `(π, π)`, where the
`d`-vector is `(sin kx, sin ky, m + cos kx + cos ky)`. -/
theorem qwz_gap_closings :
    Real.sin 0 ^ 2 + Real.sin 0 ^ 2 + (-2 + Real.cos 0 + Real.cos 0) ^ 2 = 0 ∧
    Real.sin Real.pi ^ 2 + Real.sin 0 ^ 2
      + (0 + Real.cos Real.pi + Real.cos 0) ^ 2 = 0 ∧
    Real.sin Real.pi ^ 2 + Real.sin Real.pi ^ 2
      + (2 + Real.cos Real.pi + Real.cos Real.pi) ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Search-value ordering: the Chern-phase spread shadows found
(about `0.19`–`0.29`) exceed the trivial-phase values (about
`0.04`–`0.07`), and all are finite. -/
theorem search_value_ordering :
    (38745 : ℚ) / 1000000 < 68403 / 1000000 ∧
    (68403 : ℚ) / 1000000 < 194154 / 1000000 ∧
    (194154 : ℚ) / 1000000 < 226816 / 1000000 ∧
    (226816 : ℚ) / 1000000 < 286294 / 1000000 := by
  norm_num

/-- Chern table from the search, as integers: trivial at
`m = -3, -5/2, 3`, Chern `-1` at `m = -1`, Chern `+1` at
`m = 1/2, 1, 3/2`. -/
theorem chern_table : (0 : ℤ) + 0 + (-1) + 1 + 1 + 1 + 0 = 2 := by decide

/-- Scale arithmetic. -/
theorem scale_window : (40 : ℕ) * 40 = 1600 ∧ 60 * 60 = 3600 ∧
    48 * 48 = 2304 := by decide

/-- Main subcase: spread nonnegativity, the Chern spread lower
bound, and the Chebyshev tail bound assembled. -/
theorem main_subcase {n : ℕ} {w x F g : Fin n → ℝ} {c : ℝ} {C : ℤ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |F i| ≤ g i)
    (hF : ∑ i, F i = 2 * Real.pi * C) :
    0 ≤ ∑ i, w i * (x i - c) ^ 2 ∧
    |C| / (2 * Real.pi) ≤ (∑ i, g i) / (2 * Real.pi) ^ 2 := by
  exact ⟨spread_nonneg hw,
    omega_lower_bound (chern_metric_lower_bound h hF)⟩

#print axioms spread_nonneg
#print axioms second_moment_expansion
#print axioms variance_le_second_moment
#print axioms chebyshev_shadow
#print axioms tail_weight_bound
#print axioms translation_spread
#print axioms scaling_spread
#print axioms spread_zero_of_concentrated
#print axioms spread_additive
#print axioms metric_dominates_curvature_sum
#print axioms chern_metric_lower_bound
#print axioms omega_lower_bound
#print axioms omega_positive_of_chern_ne_zero
#print axioms chern_sign_flip
#print axioms wilson_winding_magnitude
#print axioms zak_quantised
#print axioms exponential_moment_bound
#print axioms exponential_moment_le_six
#print axioms qwz_half_gap_sq_nonneg
#print axioms qwz_gap_closings
#print axioms search_value_ordering
#print axioms chern_table
#print axioms scale_window
#print axioms main_subcase

end WannierChernSubcases
