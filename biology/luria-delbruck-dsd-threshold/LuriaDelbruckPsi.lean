import Mathlib

/-!
# Luria–Delbrück / Lea–Coulson `ψ_γ` — exact elementary subcase

For `γ > 0`, `ψ_γ(x) = x * (x ^ (-γ) - (x + 1) ^ (-γ))` (real powers).
The brief asks to define `γ_i` by `ψ_{γ_i}(i+1) = ψ_{γ_i}(i+2)`, prove
uniqueness, strict decrease to `0`, and unimodality of
`(ψ_γ(n))_{n ≥ 1}` with maximum at `n = i + 2` for
`γ ∈ (γ_{i+1}, γ_i)`, plus the warm-up that `ψ_γ` is nonincreasing on
integers `n ≥ 1` for `γ > γ_0`.

This file proves only elementary exact facts and the *existence* of a
crossing `γ ∈ (0, 1)` with `ψ_γ(1) = ψ_γ(2)` (the `i = 0` equation),
via the derivative at `γ = 0` and the intermediate value theorem.
Uniqueness of `γ_i`, monotonicity in `i`, convergence to `0`,
unimodality, and the warm-up are **not** claimed. Explicitly
non-progress against the brief.
-/

namespace LuriaDelbruck

open Real Filter Topology

/-- `ψ_γ(x) = x * (x ^ (-γ) - (x + 1) ^ (-γ))` with real powers. -/
noncomputable def psi (γ x : ℝ) : ℝ := x * (x ^ (-γ) - (x + 1) ^ (-γ))

theorem psi_pos {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) : 0 < psi γ x := by
  unfold psi
  have h : (x + 1) ^ (-γ) < x ^ (-γ) :=
    Real.rpow_lt_rpow_of_neg hx (by linarith) (by linarith)
  positivity

theorem psi_zero_gamma (x : ℝ) : psi 0 x = 0 := by
  simp [psi]

theorem psi_eq_exp {γ x : ℝ} (hx : 0 < x) :
    psi γ x = x * (Real.exp ((-Real.log x) * γ)
      - Real.exp ((-Real.log (x + 1)) * γ)) := by
  unfold psi
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (by linarith : (0:ℝ) < x + 1)]
  ring_nf

theorem continuous_psi_gamma {x : ℝ} (hx : 0 < x) :
    Continuous fun γ => psi γ x := by
  have : (fun γ => psi γ x)
      = fun γ => x * (Real.exp ((-Real.log x) * γ)
        - Real.exp ((-Real.log (x + 1)) * γ)) :=
    funext fun γ => psi_eq_exp hx
  rw [this]
  fun_prop

theorem hasDerivAt_psi_gamma_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun γ => psi γ x) (x * (Real.log (x + 1) - Real.log x)) 0 := by
  have hfun : (fun γ => psi γ x)
      = fun γ => x * (Real.exp ((-Real.log x) * γ)
        - Real.exp ((-Real.log (x + 1)) * γ)) :=
    funext fun γ => psi_eq_exp hx
  rw [hfun]
  have h1 : HasDerivAt (fun γ : ℝ => Real.exp ((-Real.log x) * γ))
      (-Real.log x) 0 := by
    have h := (HasDerivAt.const_mul (-Real.log x) (hasDerivAt_id (0:ℝ))).exp
    simpa using h
  have h2 : HasDerivAt (fun γ : ℝ => Real.exp ((-Real.log (x + 1)) * γ))
      (-Real.log (x + 1)) 0 := by
    have h := (HasDerivAt.const_mul (-Real.log (x + 1)) (hasDerivAt_id (0:ℝ))).exp
    simpa using h
  have h := HasDerivAt.const_mul x (h1.sub h2)
  refine h.congr_deriv ?_
  ring

theorem psi_gamma_one {x : ℝ} (hx : 0 < x) : psi 1 x = 1 / (x + 1) := by
  unfold psi
  rw [show (-(1:ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp
  ring

theorem psi_one (γ : ℝ) : psi γ 1 = 1 - (2:ℝ) ^ (-γ) := by
  unfold psi
  norm_num

theorem strictMono_psi_one : StrictMono fun γ => psi γ 1 := by
  intro a b hab
  show psi a 1 < psi b 1
  rw [psi_one, psi_one]
  have h : (2:ℝ) ^ (-b) < (2:ℝ) ^ (-a) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  linarith

theorem psi_lt_rpow {γ x : ℝ} (_hγ : 0 < γ) (hx : 0 < x) :
    psi γ x < x ^ (1 - γ) := by
  have hpos : 0 < x * (x + 1) ^ (-γ) := by positivity
  have heq : x ^ (1 - γ) = x * x ^ (-γ) := by
    rw [show (1 - γ) = 1 + (-γ) by ring, Real.rpow_add hx, Real.rpow_one]
  unfold psi
  rw [heq]
  have : x * (x ^ (-γ) - (x + 1) ^ (-γ))
      = x * x ^ (-γ) - x * (x + 1) ^ (-γ) := by ring
  rw [this]
  linarith

theorem psi_lt_one {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 ≤ x) : psi γ x < 1 := by
  have h1 : psi γ x < x ^ (1 - γ) :=
    psi_lt_rpow (by linarith) (by linarith)
  have h2 : x ^ (1 - γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  linarith

/-- Existence (not uniqueness) of the `i = 0` crossing:
some `γ ∈ (0, 1)` has `ψ_γ(1) = ψ_γ(2)`. -/
theorem exists_gamma_zero_crossing :
    ∃ γ ∈ Set.Ioo (0:ℝ) 1, psi γ 1 = psi γ 2 := by
  set d : ℝ → ℝ := fun γ => psi γ 2 - psi γ 1 with hd
  have hderiv : HasDerivAt d (Real.log (9 / 8)) 0 := by
    have h2 := hasDerivAt_psi_gamma_zero (x := (2:ℝ)) (by norm_num)
    have h1 := hasDerivAt_psi_gamma_zero (x := (1:ℝ)) (by norm_num)
    have h := h2.sub h1
    have hlog : (2:ℝ) * (Real.log (2 + 1) - Real.log 2)
        - 1 * (Real.log (1 + 1) - Real.log 1) = Real.log (9 / 8) := by
      rw [Real.log_one]
      have e1 : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [show (9:ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num,
          Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [e1]
      norm_num
      ring
    rw [hlog] at h
    exact h
  have hpos : 0 < Real.log (9 / 8 : ℝ) :=
    Real.log_pos (by norm_num)
  -- slope of `d` at `0` tends to `log (9/8) > 0`, so `d γ > 0` for
  -- some small `γ ∈ (0, 1)`.
  have hslope : Tendsto (slope d 0) (𝓝[≠] 0) (𝓝 (Real.log (9 / 8))) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ γ in 𝓝[≠] (0:ℝ), 0 < slope d 0 γ :=
    hslope.eventually (eventually_gt_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hev
  have hev2 : ∀ᶠ γ in 𝓝 (0:ℝ), γ ≠ 0 → 0 < slope d 0 γ := hev
  rw [Metric.eventually_nhds_iff] at hev2
  obtain ⟨δ, hδ, hδ'⟩ := hev2
  set γ₀ : ℝ := min (δ / 2) (1 / 2) with hγ₀
  have hγ₀pos : 0 < γ₀ := lt_min (by linarith) (by norm_num)
  have hγ₀lt : γ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hslope_pos : 0 < slope d 0 γ₀ := by
    apply hδ' _ (ne_of_gt hγ₀pos)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hγ₀pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdγ₀ : 0 < d γ₀ := by
    have hd0 : d 0 = 0 := by simp [hd, psi_zero_gamma]
    unfold slope at hslope_pos
    simp [hd0] at hslope_pos
    -- slope d 0 γ₀ = γ₀⁻¹ • d γ₀
    have : 0 < γ₀⁻¹ * d γ₀ := by
      simpa [smul_eq_mul] using hslope_pos
    exact pos_of_mul_pos_right this (inv_nonneg.mpr hγ₀pos.le)
  have hd1 : d 1 < 0 := by
    have e2 : psi 1 2 = 1 / 3 := by
      rw [psi_gamma_one (by norm_num)]; norm_num
    have e1 : psi 1 1 = 1 / 2 := by
      rw [psi_gamma_one (by norm_num)]; norm_num
    simp [hd, e2, e1]
    norm_num
  have hcont : ContinuousOn d (Set.Icc γ₀ 1) := by
    apply Continuous.continuousOn
    exact (continuous_psi_gamma (by norm_num)).sub
      (continuous_psi_gamma (by norm_num))
  have hmem : (0:ℝ) ∈ Set.Icc (d 1) (d γ₀) := ⟨hd1.le, hdγ₀.le⟩
  have hIVT := intermediate_value_Icc' hγ₀lt.le hcont hmem
  obtain ⟨γ, hγmem, hγeq⟩ := hIVT
  have hγlt : γ < 1 := by
    rcases eq_or_lt_of_le hγmem.2 with h | h
    · exfalso
      rw [h] at hγeq
      linarith
    · exact h
  refine ⟨γ, ⟨lt_of_lt_of_le hγ₀pos hγmem.1, hγlt⟩, ?_⟩
  have : d γ = 0 := hγeq
  simp [hd] at this
  linarith [this]

end LuriaDelbruck

#print axioms LuriaDelbruck.psi_pos
#print axioms LuriaDelbruck.psi_zero_gamma
#print axioms LuriaDelbruck.psi_eq_exp
#print axioms LuriaDelbruck.continuous_psi_gamma
#print axioms LuriaDelbruck.hasDerivAt_psi_gamma_zero
#print axioms LuriaDelbruck.psi_gamma_one
#print axioms LuriaDelbruck.psi_one
#print axioms LuriaDelbruck.strictMono_psi_one
#print axioms LuriaDelbruck.psi_lt_rpow
#print axioms LuriaDelbruck.psi_lt_one
#print axioms LuriaDelbruck.exists_gamma_zero_crossing
