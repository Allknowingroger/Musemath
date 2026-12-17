import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Diagonal two-ququart states are PPT of Schmidt number at most one

Explicitly non-progress subcase of
`ppt-state-schmidt-number-three-two-ququarts`: whether a PPT density
matrix on `ℂ⁴ ⊗ ℂ⁴` of Schmidt number at least three exists is
untouched.

What is proved here: every state diagonal in the computational
product basis (indexed by `Fin 4 × Fin 4`), with nonnegative weights
summing to one, is positive semidefinite, of trace one, fixed by the
partial transpose `⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩` (hence PPT), and is the
explicit convex combination of the computational product-basis
projectors — Schmidt number at most one in explicit form, since each
basis vector is a product vector.  For contrast, the maximally
entangled projector onto `(e₀₀+e₁₁+e₂₂+e₃₃)/2` is positive
semidefinite of trace one but its partial transpose is not positive
semidefinite (negative quadratic form on `e₀₁ - e₁₀`), so it is not
PPT.
-/

namespace PPTSchmidtThreeQuquarts

open Matrix
open scoped MatrixOrder ComplexOrder

/-- Product-basis index for two ququarts. -/
abbrev Idx := Fin 4 × Fin 4

/-- Partial transpose on the second ququart:
`⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩`. -/
def pt (A : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun p q => A (p.1, q.2) (q.1, p.2)

/-- The diagonal state with weights `w`. -/
noncomputable def diagState (w : Idx → ℝ) : Matrix Idx Idx ℂ :=
  diagonal fun p => (w p : ℂ)

theorem diagState_posSemidef {w : Idx → ℝ} (hw : ∀ p, 0 ≤ w p) :
    (diagState w).PosSemidef := by
  rw [diagState, posSemidef_diagonal_iff]
  intro p
  exact_mod_cast hw p

theorem diagState_isHermitian {w : Idx → ℝ} (hw : ∀ p, 0 ≤ w p) :
    (diagState w).IsHermitian :=
  (diagState_posSemidef hw).isHermitian

theorem diagState_trace {w : Idx → ℝ} (hw : ∑ p, w p = 1) :
    (diagState w).trace = 1 := by
  rw [diagState, Matrix.trace_diagonal, ← Complex.ofReal_sum, hw]
  norm_num

/-- A diagonal matrix is fixed by the partial transpose. -/
theorem pt_diagState (w : Idx → ℝ) : pt (diagState w) = diagState w := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pt, diagState, diagonal_apply]
  by_cases h : (i, l) = (k, j)
  · have h2 : (i, j) = (k, l) := by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.symm⟩
    have hj : j = l := by
      simp only [Prod.mk.injEq] at h
      exact h.2.symm
    simp [h, hj]
  · have h2 : ¬ (i, j) = (k, l) := by
      rintro h3
      apply h
      simp only [Prod.mk.injEq] at h3 ⊢
      exact ⟨h3.1, h3.2.symm⟩
    simp [h, h2]

/-- Every diagonal state is PPT. -/
theorem diagState_ppt {w : Idx → ℝ} (hw : ∀ p, 0 ≤ w p) :
    (pt (diagState w)).PosSemidef := by
  rw [pt_diagState]
  exact diagState_posSemidef hw

/-- The computational product-basis projector at `p`. -/
noncomputable def basisProj (p : Idx) : Matrix Idx Idx ℂ :=
  vecMulVec (Pi.single p 1) (star (Pi.single p 1))

theorem basisProj_posSemidef (p : Idx) : (basisProj p).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- A diagonal state is the weighted sum of product-basis projectors:
with nonnegative weights summing to one this is a convex combination
of projectors onto product (Schmidt-rank-one) vectors, so the state
has Schmidt number at most one in this explicit form. -/
theorem diagState_eq_sum_basisProj (w : Idx → ℝ) :
    diagState w = ∑ p, (w p : ℂ) • basisProj p := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [diagState, diagonal_apply_eq, Matrix.sum_apply,
      Matrix.smul_apply, basisProj, vecMulVec_apply, Pi.star_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp only [diagState, diagonal_apply, h, if_false, Matrix.sum_apply,
      Matrix.smul_apply, basisProj, vecMulVec_apply, Pi.star_apply,
      Pi.single_apply]
    symm
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = i
    · subst hb
      simp [show ¬ j = b from fun e => h e.symm]
    · simp [show ¬ i = b from fun e => hb e.symm]

/-- The maximally entangled vector `(e₀₀+e₁₁+e₂₂+e₃₃)/2`. -/
noncomputable def phiVec : Idx → ℂ := fun p => if p.1 = p.2 then ((1 / 2 : ℝ) : ℂ) else 0

/-- Its projector. -/
noncomputable def bellProj : Matrix Idx Idx ℂ :=
  vecMulVec phiVec (star phiVec)

theorem bellProj_posSemidef : bellProj.PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem bellProj_trace : bellProj.trace = 1 := by
  simp [bellProj, Matrix.trace, Matrix.diag, vecMulVec_apply, phiVec,
    Fintype.sum_prod_type]
  norm_num [Complex.ext_iff]

/-- The test vector `e₀₁ - e₁₀`. -/
def testVec : Idx → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The partial transpose of the maximally entangled projector has
quadratic form `-1/2` on `e₀₁ - e₁₀`. -/
theorem pt_bellProj_quad :
    star testVec ⬝ᵥ (pt bellProj) *ᵥ testVec = -1 / 2 := by
  simp [dotProduct, mulVec, pt, bellProj, vecMulVec_apply, phiVec,
    testVec, Fintype.sum_prod_type, Fin.sum_univ_four, Pi.star_apply]
  norm_num [Complex.ext_iff]

/-- Hence the maximally entangled projector is not PPT. -/
theorem bellProj_not_ppt : ¬ (pt bellProj).PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg testVec
  rw [pt_bellProj_quad, Complex.le_def] at hq
  norm_num at hq

#print axioms diagState_posSemidef
#print axioms diagState_trace
#print axioms pt_diagState
#print axioms diagState_ppt
#print axioms diagState_eq_sum_basisProj
#print axioms bellProj_posSemidef
#print axioms bellProj_trace
#print axioms pt_bellProj_quad
#print axioms bellProj_not_ppt

end PPTSchmidtThreeQuquarts
