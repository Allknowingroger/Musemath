import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dissipation--coherence with eleven states: subcases

Own explicit definitions for the Left to Solve chemistry problem
`dissipation-coherence-eleven-states`.  Elementary shadows only:
coherence defined as `mean ^ 2 / variance` for a cycle time, a
conditional thermodynamic-uncertainty shadow, and the homogeneous
unicyclic ring (forward rate `kf`, backward rate `kb`, `N` states),
for which the mean and variance of the time to advance `N` net steps
are taken as the displayed formulas.  For that ring the coherence is
`N * (kf - kb) / (kf + kb)`, strictly below `N` (so below `11` for
eleven states) and at most half the cycle affinity
`N * log (kf / kb)`.  They do not decide whether an eleven-state
oscillator in the posed setting can beat the dissipation--coherence
bound: no general Markov oscillator, entropy production, or posed
definition of coherence is formalised here, and the accompanying
search shows the first-passage coherence shadow can exceed half the
affinity for inhomogeneous rings, so the definition matters.
-/

namespace DissipationCoherenceSubcases

/-- Coherence shadow: squared mean cycle time over its variance. -/
noncomputable def coherence (mu var : ℝ) : ℝ := mu ^ 2 / var

theorem coherence_nonneg {mu var : ℝ} (hvar : 0 ≤ var) :
    0 ≤ coherence mu var :=
  div_nonneg (sq_nonneg mu) hvar

theorem coherence_pos {mu var : ℝ} (hmu : mu ≠ 0) (hvar : 0 < var) :
    0 < coherence mu var :=
  div_pos (sq_pos_of_ne_zero hmu) hvar

/-- Conditional uncertainty shadow: if the relative variance is at
least `2 / Sigma`, coherence is at most `Sigma / 2`. -/
theorem coherence_le_half_of_tur {mu var Sigma : ℝ}
    (hmu : 0 < mu) (hvar : 0 < var) (hSigma : 0 < Sigma)
    (h : 2 / Sigma ≤ var / mu ^ 2) :
    coherence mu var ≤ Sigma / 2 := by
  rw [coherence, div_le_iff₀ hvar]
  have h' : 2 * mu ^ 2 ≤ var * Sigma := by
    rw [div_le_div_iff₀ hSigma (sq_pos_of_pos hmu)] at h
    linarith [h]
  nlinarith [h']

/-- A variance lower bound caps coherence. -/
theorem coherence_le_of_var_ge {mu var B : ℝ}
    (_hvar : 0 < var) (hB : 0 < B) (h : B ≤ var) :
    coherence mu var ≤ mu ^ 2 / B := by
  rw [coherence]
  exact div_le_div_of_nonneg_left (sq_nonneg mu) hB h

/-- Mean time to advance `N` net steps on a homogeneous ring. -/
noncomputable def ringMean (N kf kb : ℝ) : ℝ := N / (kf - kb)

/-- Variance of that time on a homogeneous ring. -/
noncomputable def ringVar (N kf kb : ℝ) : ℝ :=
  N * (kf + kb) / (kf - kb) ^ 3

/-- Coherence of the homogeneous ring, in closed form. -/
noncomputable def ringQ (N kf kb : ℝ) : ℝ := N * (kf - kb) / (kf + kb)

theorem ringMean_pos {N kf kb : ℝ} (hN : 0 < N) (h : kb < kf) :
    0 < ringMean N kf kb :=
  div_pos hN (sub_pos.mpr h)

theorem ringVar_pos {N kf kb : ℝ} (hN : 0 < N) (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (h : kb < kf) :
    0 < ringVar N kf kb :=
  div_pos (mul_pos hN (by linarith)) (pow_pos (sub_pos.mpr h) 3)

theorem ring_coherence_eq {N kf kb : ℝ} (hN : N ≠ 0)
    (hkf : 0 < kf) (hkb : 0 ≤ kb) (_h : kb < kf) :
    coherence (ringMean N kf kb) (ringVar N kf kb) = ringQ N kf kb := by
  rw [coherence, ringMean, ringVar, ringQ]
  field_simp

theorem ringQ_pos {N kf kb : ℝ} (hN : 0 < N) (_hkf : 0 < kf)
    (hkb : 0 ≤ kb) (h : kb < kf) :
    0 < ringQ N kf kb :=
  div_pos (mul_pos hN (sub_pos.mpr h)) (by linarith)

/-- Homogeneous-ring coherence is strictly below the state count
whenever the backward rate is positive. -/
theorem ringQ_lt_N {N kf kb : ℝ} (hN : 0 < N) (_hkf : 0 < kf)
    (hkb : 0 < kb) (h : kb < kf) :
    ringQ N kf kb < N := by
  rw [ringQ, div_lt_iff₀ (by linarith : (0:ℝ) < kf + kb)]
  nlinarith [mul_pos hN hkb]

theorem ringQ_le_N {N kf kb : ℝ} (hN : 0 < N) (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (_h : kb < kf) :
    ringQ N kf kb ≤ N := by
  rw [ringQ, div_le_iff₀ (by linarith : (0:ℝ) < kf + kb)]
  nlinarith [mul_nonneg hN.le hkb]

/-- Eleven states: homogeneous-ring coherence is below `11`. -/
theorem eleven_ringQ_lt {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (h : kb < kf) :
    ringQ 11 kf kb < 11 :=
  ringQ_lt_N (by norm_num) hkf hkb h

/-- Ratio form with `r = kb / kf`. -/
theorem ringQ_ratio {N kf r : ℝ} (hkf : kf ≠ 0) :
    ringQ N kf (r * kf) = N * (1 - r) / (1 + r) := by
  rw [ringQ]
  field_simp

/-- The logarithmic inequality behind the homogeneous bound:
`2 * (x - 1) / (x + 1) ≤ log x` for `x ≥ 1`. -/
theorem two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have h := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ x - 1 by linarith)
  have h1 : (1:ℝ) + (x - 1) = x := by ring
  rw [h1] at h
  have h2 : x - 1 + 2 = x + 1 := by ring
  rw [h2] at h
  exact h

/-- Homogeneous-ring coherence is at most half the cycle affinity
`N * log (kf / kb)`. -/
theorem ringQ_le_half_affinity {N kf kb : ℝ} (hN : 0 < N)
    (hkf : 0 < kf) (hkb : 0 < kb) (h : kb < kf) :
    ringQ N kf kb ≤ N * Real.log (kf / kb) / 2 := by
  have hx : (1:ℝ) ≤ kf / kb := by
    rw [le_div_iff₀ hkb]; linarith
  have hlog := two_mul_sub_div_add_le_log hx
  have hfrac : 2 * (kf / kb - 1) / (kf / kb + 1)
      = 2 * (kf - kb) / (kf + kb) := by
    field_simp
  rw [hfrac] at hlog
  rw [ringQ, div_le_iff₀ (by linarith : (0:ℝ) < kf + kb)]
  have hlog' : 2 * (kf - kb) ≤ Real.log (kf / kb) * (kf + kb) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < kf + kb)] at hlog
    linarith [hlog]
  nlinarith [mul_le_mul_of_nonneg_left hlog' hN.le]

theorem affinity_pos {N kf kb : ℝ} (hN : 0 < N) (hkb : 0 < kb)
    (h : kb < kf) :
    0 < N * Real.log (kf / kb) := by
  apply mul_pos hN
  apply Real.log_pos
  rw [lt_div_iff₀ hkb]; linarith

/-- Beating coherence `10` with eleven homogeneous states forces
`kb / kf < 1 / 21`. -/
theorem eleven_ringQ_gt_ten_iff {kf kb : ℝ} (hkf : 0 < kf)
    (hkb : 0 ≤ kb) :
    10 < ringQ 11 kf kb ↔ 21 * kb < kf := by
  rw [ringQ, lt_div_iff₀ (by linarith : (0:ℝ) < kf + kb)]
  constructor <;> intro h <;> nlinarith [h]

/-- Coherence grows with the state count at fixed rates. -/
theorem ringQ_mono_N {N M kf kb : ℝ} (hNM : N ≤ M) (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (h : kb < kf) :
    ringQ N kf kb ≤ ringQ M kf kb := by
  rw [ringQ, ringQ]
  apply div_le_div_of_nonneg_right _ (by linarith : (0:ℝ) ≤ kf + kb)
  exact mul_le_mul_of_nonneg_right hNM (sub_nonneg.mpr h.le)

/-- Coherence falls as the backward rate rises. -/
theorem ringQ_antitone_kb {N kf kb₁ kb₂ : ℝ} (hN : 0 < N)
    (hkf : 0 < kf) (h1 : 0 ≤ kb₁) (h12 : kb₁ ≤ kb₂) (_h2 : kb₂ < kf) :
    ringQ N kf kb₂ ≤ ringQ N kf kb₁ := by
  rw [ringQ, ringQ, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hN hkf, h12, h1]

/-- Scaling both rates leaves ring coherence unchanged. -/
theorem ringQ_scale {N kf kb c : ℝ} (hc : c ≠ 0) :
    ringQ N (c * kf) (c * kb) = ringQ N kf kb := by
  rw [ringQ, ringQ]
  field_simp

/-- Scaling both rates scales the mean time inversely. -/
theorem ringMean_scale {N kf kb c : ℝ} (hc : c ≠ 0) (h : kf ≠ kb) :
    ringMean N (c * kf) (c * kb) = ringMean N kf kb / c := by
  rw [ringMean, ringMean]
  field_simp

/-- Unicyclic shadow: entropy production rate `J * A` times the
period `1 / J` is the cycle affinity `A`. -/
theorem entropy_rate_mul_period {J A : ℝ} (hJ : J ≠ 0) :
    (J * A) * (1 / J) = A := by
  field_simp

/-- Affinities of two steps add. -/
theorem affinity_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a / b) + Real.log (b / c) = Real.log (a / c) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Fisher-information shadow: a Cramér--Rao variance bound
`1 / I ≤ var` caps coherence at `mu ^ 2 * I`. -/
theorem coherence_le_fisher {mu var I : ℝ} (hvar : 0 < var)
    (hI : 0 < I) (h : 1 / I ≤ var) :
    coherence mu var ≤ mu ^ 2 * I := by
  have h' : coherence mu var ≤ mu ^ 2 / (1 / I) :=
    coherence_le_of_var_ge hvar (by positivity) h
  rwa [div_div_eq_mul_div, div_one] at h'

/-- Search values for the eleven-state homogeneous ring, in order:
`r = 0.9, 0.5, 0.1, 0.01` gives coherence
`11/19 < 11/3 < 9 < 1089/101 < 11`. -/
theorem search_ordering :
    (11:ℝ) / 19 < 11 / 3 ∧ (11:ℝ) / 3 < 9 ∧ (9:ℝ) < 1089 / 101
      ∧ (1089:ℝ) / 101 < 11 := by
  norm_num

theorem search_values :
    ringQ 11 1 (9 / 10) = 11 / 19 ∧ ringQ 11 1 (1 / 2) = 11 / 3
      ∧ ringQ 11 1 (1 / 10) = 9 ∧ ringQ 11 1 (1 / 100) = 1089 / 101 := by
  norm_num [ringQ]

theorem scale_window :
    (11:ℝ) < 32 ∧ 2 * 11 = 22 ∧ (11:ℝ) / 2 < 11 := by
  norm_num

theorem main_subcase {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (h : kb < kf) :
    ringQ 11 kf kb < 11
      ∧ ringQ 11 kf kb ≤ 11 * Real.log (kf / kb) / 2
      ∧ 0 < ringQ 11 kf kb :=
  ⟨eleven_ringQ_lt hkf hkb h,
   ringQ_le_half_affinity (by norm_num) hkf hkb h,
   ringQ_pos (by norm_num) hkf hkb.le h⟩

#print axioms coherence_nonneg
#print axioms coherence_pos
#print axioms coherence_le_half_of_tur
#print axioms coherence_le_of_var_ge
#print axioms ringMean_pos
#print axioms ringVar_pos
#print axioms ring_coherence_eq
#print axioms ringQ_pos
#print axioms ringQ_lt_N
#print axioms ringQ_le_N
#print axioms eleven_ringQ_lt
#print axioms ringQ_ratio
#print axioms two_mul_sub_div_add_le_log
#print axioms ringQ_le_half_affinity
#print axioms affinity_pos
#print axioms eleven_ringQ_gt_ten_iff
#print axioms ringQ_mono_N
#print axioms ringQ_antitone_kb
#print axioms ringQ_scale
#print axioms ringMean_scale
#print axioms entropy_rate_mul_period
#print axioms affinity_add
#print axioms coherence_le_fisher
#print axioms search_ordering
#print axioms search_values
#print axioms scale_window
#print axioms main_subcase

end DissipationCoherenceSubcases
