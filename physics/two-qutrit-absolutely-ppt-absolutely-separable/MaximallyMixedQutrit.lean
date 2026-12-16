import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The maximally mixed two-qutrit state

Explicitly non-progress subcase of
`two-qutrit-absolutely-ppt-absolutely-separable`: whether every
absolutely PPT two-qutrit state is absolutely separable is untouched.

What is proved here is the single spectrum point
`λ₁ = … = λ₉ = 1/9`: the maximally mixed state `ρ = (1/9) • I` on
`ℂ³ ⊗ ℂ³` (indexed by `Fin 3 × Fin 3`) is positive semidefinite,
Hermitian and of trace one; it is invariant under every unitary
conjugation; its partial transpose (in the convention
`⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩`) equals itself, hence is positive
semidefinite; and it is the uniform average of the nine computational
product-basis projectors.  So this one state is both absolutely PPT
and absolutely separable in the explicit senses formalised below.
-/

namespace TwoQutritAbsolutelyPPT

open Matrix
open scoped MatrixOrder ComplexOrder

/-- Product-basis index for two qutrits. -/
abbrev Idx := Fin 3 × Fin 3

/-- The maximally mixed two-qutrit state. -/
noncomputable def rho : Matrix Idx Idx ℂ := (1 / 9 : ℝ) • 1

/-- Partial transpose on the second qutrit:
`⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩`. -/
def pt (A : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun p q => A (p.1, q.2) (q.1, p.2)

theorem rho_posSemidef : rho.PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef] at *
  exact smul_nonneg (by norm_num)
    (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)

theorem rho_isHermitian : rho.IsHermitian :=
  rho_posSemidef.isHermitian

theorem rho_trace : rho.trace = 1 := by
  simp [rho, Matrix.trace_smul, Matrix.trace_one]

/-- Unitary invariance: conjugation fixes the maximally mixed state. -/
theorem conj_rho {U : Matrix Idx Idx ℂ} (hU : U * Uᴴ = 1) :
    U * rho * Uᴴ = rho := by
  simp [rho, hU]

theorem pt_rho : pt rho = rho := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pt, rho, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
    ]
  by_cases h : i = k ∧ j = l
  · simp [h]
  · have h' : ¬ (i = k ∧ l = j) := by
      rintro ⟨h1, h2⟩; exact h ⟨h1, h2.symm⟩
    simp [h, h']

theorem pt_rho_posSemidef : (pt rho).PosSemidef := by
  rw [pt_rho]; exact rho_posSemidef

/-- Every unitary conjugate is PPT: this state is absolutely PPT. -/
theorem absolutely_ppt {U : Matrix Idx Idx ℂ} (hU : U * Uᴴ = 1) :
    (pt (U * rho * Uᴴ)).PosSemidef := by
  rw [conj_rho hU]; exact pt_rho_posSemidef

/-- The computational product-basis projector at `p`. -/
noncomputable def basisProj (p : Idx) : Matrix Idx Idx ℂ :=
  vecMulVec (Pi.single p 1) (star (Pi.single p 1))

theorem basisProj_posSemidef (p : Idx) : (basisProj p).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- `ρ` is the uniform average of the nine product-basis projectors,
hence separable in this explicit form. -/
theorem rho_eq_average_basisProj :
    rho = ∑ p : Idx, (1 / 9 : ℝ) • basisProj p := by
  ext x y
  simp only [rho, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    basisProj, vecMulVec, Pi.single_apply, Pi.star_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro p _ hp
      simp only [if_neg (Ne.symm hp), zero_mul, smul_zero]
    · simp
  · rw [if_neg h, smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = x
    · subst hp; simp [Ne.symm h]
    · simp only [if_neg (Ne.symm hp), zero_mul, smul_zero]

/-- Every unitary conjugate has the same separable form: this state
is absolutely separable in the explicit sense formalised here. -/
theorem absolutely_separable_form {U : Matrix Idx Idx ℂ}
    (hU : U * Uᴴ = 1) :
    U * rho * Uᴴ = ∑ p : Idx, (1 / 9 : ℝ) • basisProj p := by
  rw [conj_rho hU]; exact rho_eq_average_basisProj

#print axioms rho_posSemidef
#print axioms rho_trace
#print axioms conj_rho
#print axioms pt_rho
#print axioms absolutely_ppt
#print axioms rho_eq_average_basisProj
#print axioms absolutely_separable_form

end TwoQutritAbsolutelyPPT
