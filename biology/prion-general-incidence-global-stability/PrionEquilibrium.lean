import Mathlib.Tactic

/-!
# Prion model: exact positive-equilibrium characterisation

Iteration 38, Left to Solve biology problem
`prion-general-incidence-global-stability`.

Honest scope: this file does **not** prove global asymptotic stability
of the endemic equilibrium (the open problem, for `p < 1` or
`δ < μ`), does not exhibit a periodic orbit, and is explicitly
non-progress against it.  It proves the exact equilibrium algebra
underlying the statement:

1. Any equilibrium with `V, W, Q > 0` (all three right-hand sides
   zero) necessarily has `W = 1` and
   `V = (μ + λ ω Mₚ) / (τ + δ ω Mₚ)`,
   `Q = (R₀ - 1) / (τ / δ + ω Mₚ)` with `R₀ = λ τ / (δ μ)`;
   in particular a positive equilibrium exists only if `R₀ > 1`,
   and the positive equilibrium is unique when it exists.
2. Conversely, if `R₀ > 1` then those formulas give `V, Q > 0` and
   `(V, 1, Q)` is an equilibrium.

Stability (local or global), the ODE flow, and the parameter region
`p < 1` / `δ < μ` are not addressed; note the equilibrium algebra
above is independent of `k = 1 / γ` and of `p`, because `W = 1`
forces every power `W ^ (k * p)`, `W ^ k` to equal `1`.
-/

namespace Prion38

/-- Saturating incidence `f(I) = τ / (1 + ω Mₚ I)`. -/
noncomputable def incidence (tau om Mp I : ℝ) : ℝ :=
  tau / (1 + om * Mp * I)

/-- `V' = λ - V (δ + f(W^(k p) Q) W^k Q)`. -/
noncomputable def rhsV (lam del tau om Mp k p V W Q : ℝ) : ℝ :=
  lam - V * (del + incidence tau om Mp (W ^ (k * p) * Q) * W ^ k * Q)

/-- `W' = γ W (f(W^(k p) Q) V - μ W)`. -/
noncomputable def rhsW (gam tau mu om Mp k p V W Q : ℝ) : ℝ :=
  gam * W * (incidence tau om Mp (W ^ (k * p) * Q) * V - mu * W)

/-- `Q' = μ Q (W - 1)`. -/
noncomputable def rhsQ (mu W Q : ℝ) : ℝ :=
  mu * Q * (W - 1)

/-- The endemic `V` value from the brief. -/
noncomputable def vStar (lam del tau mu om Mp : ℝ) : ℝ :=
  (mu + lam * om * Mp) / (tau + del * om * Mp)

/-- The endemic `Q` value from the brief, with `R₀ = λ τ / (δ μ)`. -/
noncomputable def qStar (lam del tau mu om Mp : ℝ) : ℝ :=
  (lam * tau / (del * mu) - 1) / (tau / del + om * Mp)

section Equilibrium

variable {lam del tau mu gam om Mp k p V W Q : ℝ}

/-- Any positive equilibrium has `W = 1`, the brief's `V, Q` values,
and forces `R₀ > 1`.  Hence the positive equilibrium is unique. -/
theorem eq_of_positive_equilibrium
    (_hlam : 0 < lam) (hdel : 0 < del) (htau : 0 < tau) (hmu : 0 < mu)
    (hgam : 0 < gam) (hom : 0 ≤ om) (hMp : 0 ≤ Mp)
    (_hV : 0 < V) (hW : 0 < W) (hQ : 0 < Q)
    (heV : rhsV lam del tau om Mp k p V W Q = 0)
    (heW : rhsW gam tau mu om Mp k p V W Q = 0)
    (heQ : rhsQ mu W Q = 0) :
    W = 1 ∧ V = vStar lam del tau mu om Mp
      ∧ Q = qStar lam del tau mu om Mp
      ∧ 1 < lam * tau / (del * mu) := by
  -- `Q' = 0` with `μ, Q > 0` forces `W = 1`.
  have hW1 : W = 1 := by
    have h : mu * Q * (W - 1) = 0 := heQ
    have hne : mu * Q ≠ 0 := mul_ne_zero hmu.ne' hQ.ne'
    have := (mul_eq_zero.mp h).resolve_left hne
    linarith
  subst hW1
  simp only [rhsV, rhsW, Real.one_rpow, one_mul, mul_one] at heV heW
  -- Reduced equations, with `f = incidence tau om Mp Q`.
  set f := incidence tau om Mp Q with hf
  have hden : (0:ℝ) < 1 + om * Mp * Q := by
    have h1 : 0 ≤ om * Mp * Q :=
      mul_nonneg (mul_nonneg hom hMp) hQ.le
    linarith
  have hfpos : 0 < f := div_pos htau hden
  -- From `W' = 0`: `f * V = μ`.
  have h1 : f * V = mu := by
    have h : gam * (f * V - mu) = 0 := heW
    have hne : gam ≠ 0 := hgam.ne'
    have := (mul_eq_zero.mp h).resolve_left hne
    linarith
  -- From `V' = 0`: `λ = δ * V + μ * Q`.
  have h2 : lam = del * V + mu * Q := by
    have h : lam - V * (del + f * Q) = 0 := heV
    have hexp : V * (del + f * Q) = del * V + mu * Q := by
      have : V * (f * Q) = mu * Q := by
        calc V * (f * Q) = (f * V) * Q := by ring
        _ = mu * Q := by rw [h1]
      linarith [this]
    linarith
  -- Clearing the incidence denominator: `τ * V = μ * (1 + ω Mₚ Q)`.
  have h1' : tau * V = mu * (1 + om * Mp * Q) := by
    have h : (tau / (1 + om * Mp * Q)) * V = mu := h1
    field_simp at h
    linarith [h]
  have ha : (0:ℝ) ≤ om * Mp := mul_nonneg hom hMp
  have hdenV : (0:ℝ) < tau + del * om * Mp := by
    have : 0 ≤ del * om * Mp := by positivity
    linarith
  have hdenQ : (0:ℝ) < tau / del + om * Mp := by
    have : 0 < tau / del := div_pos htau hdel
    linarith
  -- `V` formula: `V * (τ + δ ω Mₚ) = μ + λ ω Mₚ`.
  have hVeq : V = vStar lam del tau mu om Mp := by
    rw [vStar, eq_div_iff hdenV.ne']
    have h2' : lam * (om * Mp) = (del * V + mu * Q) * (om * Mp) := by
      rw [h2]
    nlinarith [h1', h2']
  -- `Q` formula via `μ * Q * (τ + δ ω Mₚ) = λ τ - δ μ`.
  have hQkey : mu * Q * (tau + del * om * Mp) = lam * tau - del * mu := by
    have h2' : lam * tau = (del * V + mu * Q) * tau := by rw [h2]
    have h1'' : del * (tau * V) = del * (mu * (1 + om * Mp * Q)) := by
      rw [h1']
    nlinarith [h2', h1'']
  have hQeq : Q = qStar lam del tau mu om Mp := by
    rw [qStar]
    field_simp
    nlinarith [hQkey]
  -- `Q > 0` and the key identity force `λ τ > δ μ`, i.e. `R₀ > 1`.
  have hR0 : 1 < lam * tau / (del * mu) := by
    rw [lt_div_iff₀ (mul_pos hdel hmu)]
    have hpos : 0 < mu * Q * (tau + del * om * Mp) := by positivity
    nlinarith [hQkey, hpos]
  exact ⟨rfl, hVeq, hQeq, hR0⟩

/-- Conversely, if `R₀ > 1` the brief's formulas give a positive
equilibrium `(V, 1, Q)`. -/
theorem equilibrium_of_R0_gt_one
    (hlam : 0 < lam) (hdel : 0 < del) (htau : 0 < tau) (hmu : 0 < mu)
    (_hgam : 0 < gam) (hom : 0 ≤ om) (hMp : 0 ≤ Mp)
    (hR0 : 1 < lam * tau / (del * mu)) :
    0 < vStar lam del tau mu om Mp
      ∧ 0 < qStar lam del tau mu om Mp
      ∧ rhsV lam del tau om Mp k p (vStar lam del tau mu om Mp) 1
          (qStar lam del tau mu om Mp) = 0
      ∧ rhsW gam tau mu om Mp k p (vStar lam del tau mu om Mp) 1
          (qStar lam del tau mu om Mp) = 0
      ∧ rhsQ mu 1 (qStar lam del tau mu om Mp) = 0 := by
  have ha : (0:ℝ) ≤ om * Mp := mul_nonneg hom hMp
  have hdenV : (0:ℝ) < tau + del * om * Mp := by
    have : 0 ≤ del * om * Mp := by positivity
    linarith
  have hdenQ : (0:ℝ) < tau / del + om * Mp := by
    have : 0 < tau / del := div_pos htau hdel
    linarith
  have hnumV : (0:ℝ) < mu + lam * om * Mp := by
    have : 0 ≤ lam * om * Mp := by positivity
    linarith
  have hvpos : 0 < vStar lam del tau mu om Mp :=
    div_pos hnumV hdenV
  have hqpos : 0 < qStar lam del tau mu om Mp := by
    apply div_pos _ hdenQ
    linarith
  -- The two scalar equilibrium identities.
  have h1 : incidence tau om Mp (qStar lam del tau mu om Mp)
      * vStar lam del tau mu om Mp = mu := by
    rw [incidence, vStar, qStar]
    have h1q : (1:ℝ) + om * Mp
        * ((lam * tau / (del * mu) - 1) / (tau / del + om * Mp)) ≠ 0 := by
      have hq : 0 ≤ om * Mp
          * ((lam * tau / (del * mu) - 1) / (tau / del + om * Mp)) :=
        mul_nonneg ha (by
          apply div_nonneg _ hdenQ.le
          linarith)
      positivity
    have hne1 : tau + del * om * Mp ≠ 0 := hdenV.ne'
    have hne2 : tau / del + om * Mp ≠ 0 := hdenQ.ne'
    have hne3 : del ≠ 0 := hdel.ne'
    have hne4 : mu ≠ 0 := hmu.ne'
    have hne5 : mu + lam * om * Mp ≠ 0 := hnumV.ne'
    field_simp
    rw [div_eq_one_iff_eq (by
      have heq : mu * (tau + om * Mp * del)
          + om * Mp * (tau * lam - del * mu)
          = tau * (mu + om * Mp * lam) := by ring
      rw [heq]
      exact ne_of_gt (mul_pos htau
        (add_pos_of_pos_of_nonneg hmu (by positivity))))]
    ring
  have h2 : lam = del * vStar lam del tau mu om Mp
      + mu * qStar lam del tau mu om Mp := by
    rw [vStar, qStar]
    field_simp
    ring
  refine ⟨hvpos, hqpos, ?_, ?_, ?_⟩
  · simp only [rhsV, Real.one_rpow, one_mul, mul_one]
    have hexp : vStar lam del tau mu om Mp
        * (del + incidence tau om Mp (qStar lam del tau mu om Mp)
          * qStar lam del tau mu om Mp)
        = del * vStar lam del tau mu om Mp
          + mu * qStar lam del tau mu om Mp := by
      have hmul : vStar lam del tau mu om Mp
          * (incidence tau om Mp (qStar lam del tau mu om Mp)
            * qStar lam del tau mu om Mp)
          = mu * qStar lam del tau mu om Mp := by
        calc vStar lam del tau mu om Mp
              * (incidence tau om Mp (qStar lam del tau mu om Mp)
                * qStar lam del tau mu om Mp)
            = (incidence tau om Mp (qStar lam del tau mu om Mp)
                * vStar lam del tau mu om Mp)
              * qStar lam del tau mu om Mp := by ring
        _ = mu * qStar lam del tau mu om Mp := by rw [h1]
      linarith [hmul]
    linarith [h2, hexp]
  · simp only [rhsW, Real.one_rpow, one_mul, mul_one]
    rw [h1]
    ring
  · simp [rhsQ]

end Equilibrium

#print axioms eq_of_positive_equilibrium
#print axioms equilibrium_of_R0_gt_one

end Prion38
