import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# NIMFA SIS decay: exact regular-graph solution and scalar comparison

Iteration 37, Left to Solve biology problem
`nimfa-sis-decay-complete-graph-bound`.

Honest scope: this file does **not** prove the Persoons–Sensi–Prasse–
Van Mieghem conjecture for general graphs, and is explicitly
non-progress against it.  It proves two exact pieces:

1. For a `d`-regular adjacency matrix (every row sum equal to `d`) at
   effective infection rate `τ` with `τ * d = 1` (the threshold value
   for a regular graph, where `λ₁(A) = d`; that spectral fact is not
   formalised here), the uniform vector `vᵢ(t) = 1 / (1 + t)` satisfies
   the NIMFA ODE
   `vᵢ'(t) = -vᵢ(t) + τ (1 - vᵢ(t)) ∑ⱼ Aᵢⱼ vⱼ(t)`
   exactly, with `vᵢ(0) = 1`, and its average is `1 / (1 + t)`.
   So the conjectured bound `y(t) ≤ 1 / (1 + t)` is attained with
   equality on every regular graph (in particular on `K_N`, as stated
   in the brief), subject to ODE uniqueness, which is not formalised
   here: what is proved is that this explicit function is a solution.

2. A scalar comparison lemma: any positive differentiable `y` on
   `[0, t]` with `y(0) = 1` and `y'(s) ≤ -(y s) ^ 2` satisfies
   `y t ≤ 1 / (1 + t)`.  This isolates the analytic step that would
   finish the conjecture if the pointwise differential inequality
   `y'(s) ≤ -(y s) ^ 2` were known for general graphs at threshold;
   that inequality is **not** proved here and is not claimed.
-/

open Finset

namespace Nimfa37

/-- The NIMFA right-hand side for adjacency matrix `A`, effective
infection rate `τ`, and state vector `v`. -/
def nimfaRHS {N : ℕ} (A : Fin N → Fin N → ℝ) (τ : ℝ)
    (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  -v i + τ * (1 - v i) * ∑ j, A i j * v j

/-- The uniform candidate solution `vᵢ(t) = 1 / (1 + t)`. -/
noncomputable def uniformSolution {N : ℕ} (t : ℝ) (_i : Fin N) : ℝ :=
  (1 + t)⁻¹

theorem uniformSolution_zero {N : ℕ} (i : Fin N) :
    uniformSolution 0 i = 1 := by
  simp [uniformSolution]

/-- Derivative of the uniform solution. -/
theorem hasDerivAt_uniformSolution {N : ℕ} (i : Fin N) {t : ℝ}
    (ht : (1 : ℝ) + t ≠ 0) :
    HasDerivAt (fun s => uniformSolution s i) (-((1 + t)⁻¹) ^ 2) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + x)⁻¹ (-1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).inv ht
  convert h using 1
  · ext s
    simp [uniformSolution, Pi.inv_apply]
  · rw [inv_pow, neg_div, one_div]

/-- Exact solution on a regular graph at threshold rate `τ * d = 1`:
the uniform vector `1 / (1 + t)` satisfies the NIMFA ODE. -/
theorem uniformSolution_isSolution {N : ℕ} (A : Fin N → Fin N → ℝ)
    {d τ t : ℝ} (hrow : ∀ i, ∑ j, A i j = d) (hτd : τ * d = 1)
    (ht : (1 : ℝ) + t ≠ 0) (i : Fin N) :
    HasDerivAt (fun s => uniformSolution s i)
      (nimfaRHS A τ (uniformSolution t) i) t := by
  have hsum : ∑ j, A i j * uniformSolution t j = d * (1 + t)⁻¹ := by
    simp only [uniformSolution]
    rw [← Finset.sum_mul, hrow i]
  have hrhs : nimfaRHS A τ (uniformSolution t) i = -((1 + t)⁻¹) ^ 2 := by
    rw [nimfaRHS, hsum]
    simp only [uniformSolution]
    have h1 : τ * (1 - (1 + t)⁻¹) * (d * (1 + t)⁻¹)
        = (τ * d) * ((1 - (1 + t)⁻¹) * (1 + t)⁻¹) := by ring
    rw [h1, hτd]
    ring
  rw [hrhs]
  exact hasDerivAt_uniformSolution i ht

/-- The average of the uniform solution is `1 / (1 + t)`, so the
conjectured decay bound is met with equality in the regular case. -/
theorem uniformSolution_average {N : ℕ} (hN : N ≠ 0) (t : ℝ) :
    (∑ i : Fin N, uniformSolution t i) / N = (1 + t)⁻¹ := by
  simp [uniformSolution, Finset.sum_const, Finset.card_univ, hN]

/-- Scalar comparison lemma: `y' ≤ -y ^ 2`, `y 0 = 1`, `y > 0` on
`[0, t]` implies `y t ≤ 1 / (1 + t)`. -/
theorem le_inv_one_add_of_deriv_le_neg_sq {y : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hy0 : y 0 = 1)
    (hypos : ∀ s ∈ Set.Icc 0 t, 0 < y s)
    (hydiff : ∀ s ∈ Set.Icc 0 t, HasDerivAt y (deriv y s) s)
    (hy' : ∀ s ∈ Set.Icc 0 t, deriv y s ≤ -(y s) ^ 2) :
    y t ≤ (1 + t)⁻¹ := by
  -- `g s = (y s)⁻¹ - s` has nonnegative derivative, hence is monotone.
  set g : ℝ → ℝ := fun s => (y s)⁻¹ - s with hg
  have hgdiff : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (-(deriv y s) / (y s) ^ 2 - 1) s := by
    intro s hs
    have hne : y s ≠ 0 := ne_of_gt (hypos s hs)
    have h1 := (hydiff s hs).inv hne
    have h2 := h1.sub (hasDerivAt_id s)
    have hgeq : g = y⁻¹ - id := by
      rw [hg]
      ext x
      simp [Pi.sub_apply, Pi.inv_apply]
    rw [hgeq]
    exact h2
  have hgderiv : ∀ s ∈ interior (Set.Icc 0 t), 0 ≤ deriv g s := by
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs
    rw [(hgdiff s hs').deriv]
    have hpos : 0 < (y s) ^ 2 := sq_pos_of_pos (hypos s hs')
    have hle : -(deriv y s) / (y s) ^ 2 ≥ 1 := by
      rw [ge_iff_le, le_div_iff₀ hpos]
      have := hy' s hs'
      nlinarith
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      exact (hgdiff s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hgdiff s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · exact hgderiv
  have hle : g 0 ≤ g t :=
    hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [hg, hy0] at hle
  norm_num at hle
  -- `(y t)⁻¹ ≥ 1 + t > 0`, invert.
  have hyt : 0 < y t := hypos t (Set.right_mem_Icc.mpr ht)
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hinv : 1 + t ≤ (y t)⁻¹ := by linarith
  have := inv_anti₀ h1t hinv
  simpa using this

#print axioms uniformSolution_isSolution
#print axioms uniformSolution_average
#print axioms le_inv_one_add_of_deriv_le_neg_sq

end Nimfa37
