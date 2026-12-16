import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The flagged Hesse effects form a POVM

Explicitly non-progress subcase of
`flagged-hesse-ququart-projective-simulability`: whether the flagged
Hesse POVM has the smallest projective-simulability visibility
threshold among ququart POVMs is untouched.

What is proved here is that the ten effects in the brief really do
form a POVM on `ℂ^4`.  With `ω = (-1 + i√3)/2`, the nine Hesse
vectors are, for `r, k ∈ {0, 1, 2}`,

`z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}`

(embedded in `ℂ^4` with fourth coordinate `0`), the nine Hesse
effects are `z_{r,k} z_{r,k}† / 6`, and the tenth (flag) effect is
`e_3 e_3†`.  Each effect is positive semidefinite, the Hesse
effects have trace `1/3`, the flag effect has trace `1`, and the
ten effects sum to the identity.  Depolarising at visibility
`v ∈ [0, 1]` preserves positive semidefiniteness and the trace of
each of these effects.
-/

namespace FlaggedHesse

open Matrix
open scoped MatrixOrder ComplexOrder

/-- The primitive cube root of unity `ω = (-1 + i√3)/2`. -/
noncomputable def ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

theorem ω_sq_add : ω ^ 2 + ω + 1 = 0 := by
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [ω]
  linear_combination (-1 / 4 : ℂ) * h + ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_mul_I

theorem ω_sq : ω ^ 2 = -1 - ω := by
  linear_combination ω_sq_add

theorem ω_cube : ω ^ 3 = 1 := by
  have h := ω_sq_add
  linear_combination (ω - 1) * h

theorem conj_ω : starRingEnd ℂ ω = -1 - ω := by
  simp only [ω, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

theorem ω_mul_conj : ω * starRingEnd ℂ ω = 1 := by
  rw [conj_ω]
  linear_combination -ω_sq_add

/-- The nine Hesse vectors, as an explicit table.  Row `r` is
`e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` in coordinates `0, 1, 2, 3`. -/
noncomputable def z (r k : Fin 3) : Fin 4 → ℂ :=
  ![![0, 1, -ω ^ k.val, 0],
    ![-ω ^ k.val, 0, 1, 0],
    ![1, -ω ^ k.val, 0, 0]] r

/-- The nine Hesse effects `z_{r,k} z_{r,k}† / 6`. -/
noncomputable def hesseEffect (r k : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 6 : ℝ) • vecMulVec (z r k) (star (z r k))

/-- The flag effect `e_3 e_3†`. -/
noncomputable def flagEffect : Matrix (Fin 4) (Fin 4) ℂ :=
  vecMulVec ![0, 0, 0, 1] (star ![0, 0, 0, 1])

theorem posSemidef_smul_nonneg {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M.PosSemidef) :
    (c • M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef] at hM ⊢
  exact smul_nonneg hc hM

theorem hesseEffect_posSemidef (r k : Fin 3) :
    (hesseEffect r k).PosSemidef :=
  posSemidef_smul_nonneg (by norm_num) (posSemidef_vecMulVec_self_star _)

theorem flagEffect_posSemidef : flagEffect.PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem hesseEffect_trace (r k : Fin 3) :
    (hesseEffect r k).trace = 1 / 3 := by
  fin_cases r <;> fin_cases k <;>
    simp [hesseEffect, z, Matrix.trace, Fin.sum_univ_four, vecMulVec,
      conj_ω, ω_sq] <;>
    ring_nf <;>
    linear_combination (-1 / 6 : ℂ) * ω_sq_add

theorem flagEffect_trace : flagEffect.trace = 1 := by
  simp [flagEffect, Matrix.trace, Fin.sum_univ_four, vecMulVec]

/-- The ten flagged Hesse effects sum to the identity on `ℂ^4`. -/
theorem sum_effects : (∑ r : Fin 3, ∑ k : Fin 3, hesseEffect r k)
    + flagEffect = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hesseEffect, flagEffect, z, Fin.sum_univ_three, vecMulVec,
      conj_ω, ω_sq] <;>
    ring_nf <;>
    linear_combination (-1 / 3 : ℂ) * ω_sq_add

/-- Depolarisation at visibility `v`, as in the brief. -/
noncomputable def depol (v : ℝ) (E : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  v • E + ((1 - v) * (E.trace.re / 4)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

theorem depol_posSemidef {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hE : E.PosSemidef)
    (htr : 0 ≤ E.trace.re) : (depol v E).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef] at hE ⊢
  apply add_nonneg (smul_nonneg hv0 hE)
  apply smul_nonneg _ zero_le_one
  exact mul_nonneg (sub_nonneg.mpr hv1) (div_nonneg htr (by norm_num))

theorem depol_trace_of_trace_eq {v t : ℝ}
    {E : Matrix (Fin 4) (Fin 4) ℂ} (hE : E.trace = t) :
    (depol v E).trace = t := by
  simp [depol, Matrix.trace_add, Matrix.trace_smul, hE]
  ring

theorem depol_hesseEffect_trace (v : ℝ) (r k : Fin 3) :
    (depol v (hesseEffect r k)).trace = 1 / 3 := by
  simpa using depol_trace_of_trace_eq (v := v) (t := (1 / 3 : ℝ)) (by rw [hesseEffect_trace r k]; norm_num)

theorem depol_flagEffect_trace (v : ℝ) :
    (depol v flagEffect).trace = 1 :=
  depol_trace_of_trace_eq (t := (1 : ℝ)) (by rw [flagEffect_trace]; norm_num)

#print axioms hesseEffect_posSemidef
#print axioms flagEffect_posSemidef
#print axioms hesseEffect_trace
#print axioms flagEffect_trace
#print axioms sum_effects
#print axioms depol_posSemidef
#print axioms depol_hesseEffect_trace
#print axioms depol_flagEffect_trace

end FlaggedHesse
