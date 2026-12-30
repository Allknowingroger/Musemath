import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform dissipation--coherence with fewer than 32 states: subcases

Own explicit definitions for the Left to Solve chemistry problem
`dissipation-coherence-uniform-fewer-32-states`.  Elementary shadows
only: a uniform unicyclic ring with `N` states, forward rate `kf` and
backward rate `kb` on every edge, whose cycle-time mean and variance
are taken as the displayed formulas.  Its coherence
`mean ^ 2 / variance = N * (kf - kb) / (kf + kb)` is strictly below
`N`, hence below `32` when `N ≤ 31`, and at most half the cycle
affinity `N * log (kf / kb)`.  Approaching the state count forces the
rate ratio, and hence the affinity, to blow up: coherence above `30`
with `31` states needs `kb / kf < 1 / 61`.  They do not decide the
posed problem: no general oscillator, entropy production, or posed
definition of "uniform" or of the bound is formalised here, and the
accompanying search shows an inhomogeneous first-passage shadow can
exceed half the affinity at small affinity, so the definition
matters.  Explicitly non-progress.
-/

namespace UniformDissipationCoherenceSubcases

/-- Coherence shadow: squared mean cycle time over its variance. -/
noncomputable def coherence (mu var : ℝ) : ℝ := mu ^ 2 / var

/-- Mean cycle time of the uniform ring. -/
noncomputable def ringMean (N kf kb : ℝ) : ℝ := N / (kf - kb)

/-- Variance of the cycle time of the uniform ring. -/
noncomputable def ringVar (N kf kb : ℝ) : ℝ :=
  N * (kf + kb) / (kf - kb) ^ 3

/-- Coherence of the uniform ring, in closed form. -/
noncomputable def ringQ (N kf kb : ℝ) : ℝ := N * (kf - kb) / (kf + kb)

/-- Cycle affinity of the uniform ring. -/
noncomputable def ringAffinity (N kf kb : ℝ) : ℝ := N * Real.log (kf / kb)

theorem coherence_nonneg {mu var : ℝ} (hvar : 0 ≤ var) :
    0 ≤ coherence mu var :=
  div_nonneg (sq_nonneg mu) hvar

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

theorem ringQ_pos {N kf kb : ℝ} (hN : 0 < N) (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (h : kb < kf) :
    0 < ringQ N kf kb :=
  div_pos (mul_pos hN (sub_pos.mpr h)) (by linarith)

/-- Coherence is strictly below the state count. -/
theorem ringQ_lt_N {N kf kb : ℝ} (hN : 0 < N) (_hkf : 0 < kf)
    (hkb : 0 < kb) (h : kb < kf) :
    ringQ N kf kb < N := by
  rw [ringQ, div_lt_iff₀ (by linarith : (0:ℝ) < kf + kb)]
  nlinarith [mul_pos hN hkb]

/-- Fewer than 32 states: coherence below 32. -/
theorem ringQ_lt_32 {N kf kb : ℝ} (hN : 0 < N) (hN31 : N ≤ 31)
    (hkf : 0 < kf) (hkb : 0 < kb) (h : kb < kf) :
    ringQ N kf kb < 32 :=
  lt_of_lt_of_le (ringQ_lt_N hN hkf hkb h) (by linarith)

/-- Ratio form with `r = kb / kf`. -/
theorem ringQ_ratio {N kf kb : ℝ} (hkf : kf ≠ 0) (h : kf + kb ≠ 0) :
    ringQ N kf kb = N * (1 - kb / kf) / (1 + kb / kf) := by
  rw [ringQ]
  field_simp

/-- The logarithmic inequality behind the affinity bound. -/
theorem two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rwa [show (1:ℝ) + (x - 1) = x by ring,
    show (x - 1) + 2 = x + 1 by ring] at h

/-- Coherence at most half the cycle affinity. -/
theorem ringQ_le_half_affinity {N kf kb : ℝ} (hN : 0 ≤ N)
    (hkf : 0 < kf) (hkb : 0 < kb) (h : kb ≤ kf) :
    ringQ N kf kb ≤ ringAffinity N kf kb / 2 := by
  have hx : (1:ℝ) ≤ kf / kb := by
    rw [le_div_iff₀ hkb]; linarith
  have hlog := two_mul_sub_div_add_le_log hx
  have heq : 2 * (kf / kb - 1) / (kf / kb + 1)
      = 2 * (kf - kb) / (kf + kb) := by
    field_simp
  rw [heq] at hlog
  rw [ringQ, ringAffinity]
  have hN2 : N * (2 * (kf - kb) / (kf + kb)) ≤ N * Real.log (kf / kb) :=
    mul_le_mul_of_nonneg_left hlog hN
  have hpos : (0:ℝ) < kf + kb := by linarith
  rw [div_le_iff₀ hpos] at *
  nlinarith [hN2, hpos]

theorem ringAffinity_pos {N kf kb : ℝ} (hN : 0 < N)
    (hkf : 0 < kf) (hkb : 0 < kb) (h : kb < kf) :
    0 < ringAffinity N kf kb := by
  rw [ringAffinity]
  apply mul_pos hN
  rw [Real.log_pos_iff (div_pos hkf hkb).le]
  rw [one_lt_div hkb]; exact h

/-- Beating a target `c < N` forces a small rate ratio. -/
theorem ratio_lt_of_ringQ_gt {N kf kb c : ℝ} (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (hc : c < N) (hc0 : 0 ≤ c) (h : c < ringQ N kf kb) :
    kb / kf < (N - c) / (N + c) := by
  have hsum : (0:ℝ) < kf + kb := by linarith
  rw [ringQ, lt_div_iff₀ hsum] at h
  rw [div_lt_div_iff₀ hkf (by linarith : (0:ℝ) < N + c)]
  nlinarith [h, mul_pos hkf (show (0:ℝ) < N - c by linarith)]

/-- With 31 states, coherence above 30 needs `kb / kf < 1 / 61`. -/
theorem ratio_lt_of_ringQ_gt_30 {kf kb : ℝ} (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (h : 30 < ringQ 31 kf kb) :
    kb / kf < 1 / 61 := by
  have := ratio_lt_of_ringQ_gt hkf hkb (by norm_num : (30:ℝ) < 31) (by norm_num) h
  norm_num at this ⊢
  exact this

/-- Conversely a small enough ratio beats the target. -/
theorem ringQ_gt_of_ratio_lt {N kf kb c : ℝ} (hkf : 0 < kf)
    (hkb : 0 ≤ kb) (hcN : c < N) (hc : 0 ≤ c)
    (h : kb / kf < (N - c) / (N + c)) :
    c < ringQ N kf kb := by
  have hsum : (0:ℝ) < kf + kb := by linarith
  rw [ringQ, lt_div_iff₀ hsum]
  rw [div_lt_div_iff₀ hkf (by linarith : (0:ℝ) < N + c)] at h
  nlinarith [h]

/-- Coherence is monotone in the state count. -/
theorem ringQ_mono_N {N M kf kb : ℝ} (hNM : N ≤ M)
    (hkf : 0 < kf) (hkb : 0 ≤ kb) (h : kb < kf) :
    ringQ N kf kb ≤ ringQ M kf kb := by
  rw [ringQ, ringQ]
  gcongr

/-- Coherence is antitone in the backward rate. -/
theorem ringQ_anti_kb {N kf kb kb' : ℝ} (hN : 0 ≤ N)
    (hkf : 0 < kf) (hkb : 0 ≤ kb) (h : kb ≤ kb') (_h' : kb' < kf) :
    ringQ N kf kb' ≤ ringQ N kf kb := by
  rw [ringQ, ringQ, div_le_div_iff₀ (by linarith : (0:ℝ) < kf + kb')
    (by linarith : (0:ℝ) < kf + kb)]
  nlinarith [mul_nonneg hN (sub_nonneg.mpr h), h, hkf]

/-- Scaling both rates leaves coherence unchanged. -/
theorem ringQ_scale {N kf kb t : ℝ} (ht : t ≠ 0)
    (h : kf + kb ≠ 0) :
    ringQ N (t * kf) (t * kb) = ringQ N kf kb := by
  rw [ringQ, ringQ]
  field_simp

/-- Scaling both rates scales the mean time inversely. -/
theorem ringMean_scale {N kf kb t : ℝ} (ht : t ≠ 0)
    (h : kf - kb ≠ 0) :
    ringMean N (t * kf) (t * kb) = ringMean N kf kb / t := by
  rw [ringMean, ringMean]
  field_simp

/-- Steady current shadow: cycles per unit time. -/
noncomputable def ringCurrent (N kf kb : ℝ) : ℝ := (kf - kb) / N

/-- Current variance-rate shadow. -/
noncomputable def ringCurrentVar (N kf kb : ℝ) : ℝ :=
  (kf + kb) / N ^ 2

/-- Current coherence `J / D` equals the cycle-time coherence. -/
theorem current_coherence_eq {N kf kb : ℝ} (hN : N ≠ 0)
    (h : kf + kb ≠ 0) :
    ringCurrent N kf kb / ringCurrentVar N kf kb = ringQ N kf kb := by
  rw [ringCurrent, ringCurrentVar, ringQ]
  field_simp

/-- Entropy-production rate shadow: current times affinity. -/
theorem entropy_rate_eq {N kf kb : ℝ} (hN : N ≠ 0) :
    ringCurrent N kf kb * ringAffinity N kf kb
      = (kf - kb) * Real.log (kf / kb) := by
  rw [ringCurrent, ringAffinity]
  field_simp

/-- Search values: `N = 31`, ratio `1 / 10` gives `Q = 279 / 11`. -/
theorem search_value_31 : ringQ 31 10 1 = 279 / 11 := by
  rw [ringQ]; norm_num

/-- Search values: `N = 31`, ratio `1 / 100` gives `Q = 3069 / 101`. -/
theorem search_value_31_small : ringQ 31 100 1 = 3069 / 101 := by
  rw [ringQ]; norm_num

theorem scale_window : (31:ℝ) < 32 ∧ (30:ℝ) / 31 < 1 ∧
    (1:ℝ) / 61 < 1 / 60 := by
  norm_num

theorem main_subcase {N kf kb : ℝ} (hN : 0 < N) (hN31 : N ≤ 31)
    (hkf : 0 < kf) (hkb : 0 < kb) (h : kb < kf) :
    ringQ N kf kb < 32 ∧
    ringQ N kf kb ≤ ringAffinity N kf kb / 2 ∧
    coherence (ringMean N kf kb) (ringVar N kf kb) = ringQ N kf kb :=
  ⟨ringQ_lt_32 hN hN31 hkf hkb h,
   ringQ_le_half_affinity hN.le hkf hkb h.le,
   ring_coherence_eq (ne_of_gt hN) hkf hkb.le h⟩

#print axioms coherence_nonneg
#print axioms ringMean_pos
#print axioms ringVar_pos
#print axioms ring_coherence_eq
#print axioms ringQ_pos
#print axioms ringQ_lt_N
#print axioms ringQ_lt_32
#print axioms ringQ_ratio
#print axioms two_mul_sub_div_add_le_log
#print axioms ringQ_le_half_affinity
#print axioms ringAffinity_pos
#print axioms ratio_lt_of_ringQ_gt
#print axioms ratio_lt_of_ringQ_gt_30
#print axioms ringQ_gt_of_ratio_lt
#print axioms ringQ_mono_N
#print axioms ringQ_anti_kb
#print axioms ringQ_scale
#print axioms ringMean_scale
#print axioms current_coherence_eq
#print axioms entropy_rate_eq
#print axioms search_value_31
#print axioms search_value_31_small
#print axioms scale_window
#print axioms main_subcase

end UniformDissipationCoherenceSubcases
