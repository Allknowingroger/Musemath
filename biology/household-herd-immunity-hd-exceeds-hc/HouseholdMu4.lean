import Mathlib.Tactic

/-!
# Household SIR model: exact `μ₄` for exponential infectious periods

Iteration 39, Left to Solve biology problem
`household-herd-immunity-hd-exceeds-hc`.

Honest scope: this file does **not** prove Conjecture 4.12
(`h̃_D > h_C` for household size `n ≥ 4`), for `n = 4` or in general,
and is explicitly non-progress against it.  It proves the exact
algebraic input for the brief's first target (`n = 4`,
`T_I ~ Exp(1)`, so the Laplace transform is `φ(θ) = 1 / (1 + θ)`):

1. The coefficients `β₁, β₂, β₃` determined by the brief's equations
   `∑_{i=1}^{k} C(k,i) β_i φ(i λ_L)^{k-i} = k` for `k = 1, 2, 3` have
   the closed forms `β₁ = 1`, `β₂ = 2λ_L / (1 + λ_L)` and
   `β₃ = 3λ_L²(2λ_L + 3) / ((1 + λ_L)²(2λ_L + 1))`.
2. Consequently
   `μ₄(λ_L) = 4 - (3β₁φ(λ_L)³ + 3β₂φ(2λ_L)² + β₃φ(3λ_L))`
   equals the explicit rational function below, and likewise
   `μ₂(λ_L) = (2λ_L + 1) / (λ_L + 1)` and
   `μ₃(λ_L) = (6λ_L³ + 13λ_L² + 6λ_L + 1) / ((λ_L + 1)²(2λ_L + 1))`
   (the values entering the `h_C` equation at `n = 4`).
3. For `λ_L > 0`, `1 < μ₄(λ_L) < 4`; hence with `E[T_I] = 1`,
   `λ_G < R_* = μ₄(λ_L) λ_G < 4λ_G` for `λ_G > 0`.

Neither `h_C` nor `h̃_D` is defined or compared here; the
transcendental final-size equation for `h̃_D` is not addressed.
-/

namespace Household39

/-- Laplace transform of an `Exp(1)` infectious period. -/
noncomputable def phi (θ : ℝ) : ℝ := 1 / (1 + θ)

/-- The brief's `μ₄(λ_L)` in terms of `β₁, β₂, β₃`. -/
noncomputable def mu4 (b1 b2 b3 L : ℝ) : ℝ :=
  4 - (3 * b1 * phi L ^ 3 + 3 * b2 * phi (2 * L) ^ 2 + b3 * phi (3 * L))

/-- The brief's `μ₃(λ_L)` in terms of `β₁, β₂`. -/
noncomputable def mu3 (b1 b2 L : ℝ) : ℝ :=
  3 - (2 * b1 * phi L ^ 2 + b2 * phi (2 * L))

/-- The brief's `μ₂(λ_L)` in terms of `β₁`. -/
noncomputable def mu2 (b1 L : ℝ) : ℝ :=
  2 - b1 * phi L

/-- Closed form for `μ₄(λ_L)`, `T_I ~ Exp(1)`. -/
noncomputable def mu4Closed (L : ℝ) : ℝ :=
  (48 * L ^ 6 + 196 * L ^ 5 + 310 * L ^ 4 + 217 * L ^ 3 + 73 * L ^ 2
    + 13 * L + 1) / ((1 + L) ^ 3 * (2 * L + 1) ^ 2 * (3 * L + 1))

/-- The `β` equations for `k = 1, 2, 3` determine `β₁, β₂, β₃` in
closed form when `T_I ~ Exp(1)` and `λ_L > 0`. -/
theorem beta_eq_of_equations {b1 b2 b3 L : ℝ} (hL : 0 < L)
    (h1 : b1 = 1)
    (h2 : 2 * b1 * phi L + b2 = 2)
    (h3 : 3 * b1 * phi L ^ 2 + 3 * b2 * phi (2 * L) + b3 = 3) :
    b1 = 1 ∧ b2 = 2 * L / (1 + L)
      ∧ b3 = 3 * L ^ 2 * (2 * L + 3) / ((1 + L) ^ 2 * (2 * L + 1)) := by
  have h1L : (1 : ℝ) + L ≠ 0 := by positivity
  have h2L : (2 : ℝ) * L + 1 ≠ 0 := by positivity
  refine ⟨h1, ?_, ?_⟩
  · have : b2 = 2 - 2 * phi L := by rw [h1] at h2; linarith
    rw [this]; unfold phi; field_simp; ring
  · have hb2 : b2 = 2 * L / (1 + L) := by
      have : b2 = 2 - 2 * phi L := by rw [h1] at h2; linarith
      rw [this]; unfold phi; field_simp; ring
    have : b3 = 3 - 3 * phi L ^ 2 - 3 * b2 * phi (2 * L) := by
      rw [h1] at h3; linarith
    rw [this, hb2]; unfold phi; field_simp; ring

/-- Exact `μ₂, μ₃, μ₄` for `n = 4`, `T_I ~ Exp(1)`, from the `β`
equations. -/
theorem mu_eq_of_beta_equations {b1 b2 b3 L : ℝ} (hL : 0 < L)
    (h1 : b1 = 1)
    (h2 : 2 * b1 * phi L + b2 = 2)
    (h3 : 3 * b1 * phi L ^ 2 + 3 * b2 * phi (2 * L) + b3 = 3) :
    mu2 b1 L = (2 * L + 1) / (1 + L)
      ∧ mu3 b1 b2 L
        = (6 * L ^ 3 + 13 * L ^ 2 + 6 * L + 1) / ((1 + L) ^ 2 * (2 * L + 1))
      ∧ mu4 b1 b2 b3 L = mu4Closed L := by
  obtain ⟨hb1, hb2, hb3⟩ := beta_eq_of_equations hL h1 h2 h3
  have h1L : (1 : ℝ) + L ≠ 0 := by positivity
  have h2L : (2 : ℝ) * L + 1 ≠ 0 := by positivity
  have h3L : (3 : ℝ) * L + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold mu2 phi; rw [hb1]; field_simp; ring
  · unfold mu3 phi; rw [hb1, hb2]; field_simp; ring
  · unfold mu4 mu4Closed phi; rw [hb1, hb2, hb3]; field_simp; ring

/-- For `λ_L > 0`, `1 < μ₄(λ_L) < 4` (`T_I ~ Exp(1)`). -/
theorem one_lt_mu4Closed_lt_four {L : ℝ} (hL : 0 < L) :
    1 < mu4Closed L ∧ mu4Closed L < 4 := by
  have hden : (0 : ℝ) < (1 + L) ^ 3 * (2 * L + 1) ^ 2 * (3 * L + 1) := by
    positivity
  have hsub1 : mu4Closed L - 1
      = 3 * L * (12 * L ^ 5 + 48 * L ^ 4 + 73 * L ^ 3 + 45 * L ^ 2
          + 11 * L + 1) / ((1 + L) ^ 3 * (2 * L + 1) ^ 2 * (3 * L + 1)) := by
    unfold mu4Closed
    field_simp
    ring
  have hsub4 : 4 - mu4Closed L
      = 3 * (4 * L ^ 5 + 18 * L ^ 4 + 37 * L ^ 3 + 29 * L ^ 2 + 9 * L + 1)
          / ((1 + L) ^ 3 * (2 * L + 1) ^ 2 * (3 * L + 1)) := by
    unfold mu4Closed
    field_simp
    ring
  constructor
  · have : 0 < mu4Closed L - 1 := by
      rw [hsub1]; positivity
    linarith
  · have : 0 < 4 - mu4Closed L := by
      rw [hsub4]; positivity
    linarith

/-- With `E[T_I] = 1` (`T_I ~ Exp(1)`), the household reproduction
number `R_* = μ₄(λ_L) λ_G` satisfies `λ_G < R_* < 4λ_G`. -/
theorem rStar_bounds {b1 b2 b3 L G : ℝ} (hL : 0 < L) (hG : 0 < G)
    (h1 : b1 = 1)
    (h2 : 2 * b1 * phi L + b2 = 2)
    (h3 : 3 * b1 * phi L ^ 2 + 3 * b2 * phi (2 * L) + b3 = 3) :
    G < mu4 b1 b2 b3 L * G ∧ mu4 b1 b2 b3 L * G < 4 * G := by
  obtain ⟨-, -, hmu⟩ := mu_eq_of_beta_equations hL h1 h2 h3
  obtain ⟨hlo, hhi⟩ := one_lt_mu4Closed_lt_four hL
  rw [hmu]
  constructor
  · have := mul_lt_mul_of_pos_right hlo hG
    simpa using this
  · have := mul_lt_mul_of_pos_right hhi hG
    simpa using this

#print axioms beta_eq_of_equations
#print axioms mu_eq_of_beta_equations
#print axioms one_lt_mu4Closed_lt_four
#print axioms rStar_bounds

end Household39
