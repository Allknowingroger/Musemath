import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The Bell projector in the two-copy cloning game

Explicitly non-progress subcase of
`exact-two-copy-quantum-cloning-game`: the exact supremum of the
four-challenge average pass probability over all finite dimensions,
states and response unitaries is untouched.

What is proved here is the single-pair frame: in coordinates
`00, 01, 10, 11` (indexed by `Fin 4`), the Bell projector
`|Φ⁺⟩⟨Φ⁺|` for `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` is positive
semidefinite, Hermitian, idempotent and of trace one; its
expectation in any positive semidefinite trace-one density matrix
lies in `[0, 1]`; hence an average of four such single-pair pass
probabilities is at most `1`.
-/

namespace TwoCopyCloning

open Matrix
open scoped MatrixOrder ComplexOrder

/-- The unnormalised Bell vector `|00⟩ + |11⟩`. -/
def w : Fin 4 → ℂ := ![1, 0, 0, 1]

/-- The unnormalised vector `|00⟩ - |11⟩`. -/
def u : Fin 4 → ℂ := ![1, 0, 0, -1]

/-- The Bell projector `|Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellProj : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • vecMulVec w (star w)

theorem bellProj_posSemidef : bellProj.PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef] at *
  exact smul_nonneg (by norm_num)
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star w))

theorem bellProj_isHermitian : bellProj.IsHermitian :=
  bellProj_posSemidef.isHermitian

theorem bellProj_trace : bellProj.trace = 1 := by
  simp [bellProj, w, Matrix.trace, Fin.sum_univ_four, vecMulVec]
  norm_num

theorem bellProj_idempotent : bellProj * bellProj = bellProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellProj, w, Matrix.mul_apply, Fin.sum_univ_four, vecMulVec] <;>
    norm_num

theorem quad_w (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    star w ⬝ᵥ (ρ *ᵥ w) = ρ 0 0 + ρ 0 3 + ρ 3 0 + ρ 3 3 := by
  simp [w, dotProduct, mulVec, Fin.sum_univ_four]
  ring

theorem quad_u (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    star u ⬝ᵥ (ρ *ᵥ u) = ρ 0 0 - ρ 0 3 - ρ 3 0 + ρ 3 3 := by
  simp [u, dotProduct, mulVec, Fin.sum_univ_four]
  ring

theorem expectation_eq (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (bellProj * ρ).trace
      = ((1 / 2 : ℝ) : ℂ) * (ρ 0 0 + ρ 0 3 + ρ 3 0 + ρ 3 3) := by
  simp [bellProj, w, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
    vecMulVec]
  ring

/-- The Bell-projector expectation in a density matrix is a
probability: it lies in `[0, 1]`. -/
theorem expectation_mem {ρ : Matrix (Fin 4) (Fin 4) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ ((bellProj * ρ).trace).re ∧ ((bellProj * ρ).trace).re ≤ 1 := by
  have hplus := hρ.dotProduct_mulVec_nonneg w
  have hminus := hρ.dotProduct_mulVec_nonneg u
  rw [quad_w] at hplus
  rw [quad_u] at hminus
  have hd1 : (0 : ℂ) ≤ ρ 1 1 := hρ.diag_nonneg
  have hd2 : (0 : ℂ) ≤ ρ 2 2 := hρ.diag_nonneg
  have htrace : ρ 0 0 + ρ 1 1 + ρ 2 2 + ρ 3 3 = 1 := by
    have h := htr
    simp [Matrix.trace, Fin.sum_univ_four] at h
    linear_combination h
  have hp := (Complex.le_def.mp hplus).1
  have hm := (Complex.le_def.mp hminus).1
  have h1 := (Complex.le_def.mp hd1).1
  have h2 := (Complex.le_def.mp hd2).1
  have ht := congrArg Complex.re htrace
  rw [expectation_eq]
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re,
    Complex.one_re] at hp hm h1 h2 ht
  simp only [Complex.re_ofReal_mul, Complex.add_re]
  constructor <;> linarith

/-- An average of four pass probabilities, each in `[0, 1]`, is at
most `1` (and nonnegative). -/
theorem average_mem {a : Fin 4 → ℝ}
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    0 ≤ (∑ x, a x) / 4 ∧ (∑ x, a x) / 4 ≤ 1 := by
  have h0 := (ha 0).1
  have h1 := (ha 1).1
  have h2 := (ha 2).1
  have h3 := (ha 3).1
  have g0 := (ha 0).2
  have g1 := (ha 1).2
  have g2 := (ha 2).2
  have g3 := (ha 3).2
  simp [Fin.sum_univ_four]
  constructor <;> linarith

#print axioms bellProj_posSemidef
#print axioms bellProj_trace
#print axioms bellProj_idempotent
#print axioms expectation_mem
#print axioms average_mem

end TwoCopyCloning
