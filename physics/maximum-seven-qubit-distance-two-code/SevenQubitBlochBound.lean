import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Local Bloch bound for a distance-two code

Explicitly non-progress subcase of
`maximum-seven-qubit-distance-two-code`: the maximum rank
(24, 25 or 26) is untouched.  Fix one qubit and write `X, Y, Z`
for its three Pauli operators, viewed abstractly as pairwise
anticommuting Hermitian involutions on a complex inner-product
space.  If a nonzero orthogonal projector `P` detects them in the
Knill--Laflamme sense, `P X P = cX • P` and similarly for `Y, Z`,
then the scalars are real and satisfy the Bloch-ball bound
`cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2 ≤ 1`.
-/

namespace SevenQubitBlochBound

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- A nonzero idempotent operator has a unit vector in its range
fixed by it. -/
theorem exists_unit_fixed {P : E →L[ℂ] E} (hP : P ≠ 0) (hPP : P * P = P) :
    ∃ v : E, P v = v ∧ ‖v‖ = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, P u ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (ContinuousLinearMap.ext h)
  refine ⟨(‖P u‖⁻¹ : ℂ) • P u, ?_, norm_smul_inv_norm hu⟩
  rw [map_smul]
  congr 1
  have h := congrFun (congrArg DFunLike.coe hPP) u
  simpa [mul_apply] using h

/-- The detection scalar for a Hermitian operator is the expectation
in any unit code vector, hence is real. -/
theorem expectation_eq_of_detects {P A : E →L[ℂ] E} {c : ℂ} {v : E}
    (hPstar : star P = P) (hAstar : star A = A)
    (hdet : P * A * P = c • P) (hv : P v = v) (hvnorm : ‖v‖ = 1) :
    inner ℂ v (A v) = c ∧ c.im = 0 := by
  have hexp : inner ℂ v (A v) = c := by
    have h1 : inner ℂ v (A v) = inner ℂ (P v) (A (P v)) := by rw [hv]
    have h2 : inner ℂ (P v) (A (P v)) = inner ℂ v (P (A (P v))) := by
      have h := adjoint_inner_right P v (A (P v))
      rw [← star_eq_adjoint, hPstar] at h
      exact h.symm
    have h3 : P (A (P v)) = c • v := by
      have h := congrFun (congrArg DFunLike.coe hdet) v
      simpa [mul_apply, hv] using h
    rw [h1, h2, h3, inner_smul_right, inner_self_eq_norm_sq_to_K, hvnorm]
    simp
  refine ⟨hexp, ?_⟩
  have hreal : (starRingEnd ℂ) c = c := by
    rw [← hexp]
    have h := inner_conj_symm (𝕜 := ℂ) v (A v)
    have h2 := adjoint_inner_right A v v
    rw [← star_eq_adjoint, hAstar] at h2
    calc (starRingEnd ℂ) (inner ℂ v (A v))
        = (starRingEnd ℂ) (inner ℂ (A v) v) := by rw [h2]
      _ = inner ℂ v (A v) := h
  exact Complex.conj_eq_iff_im.mp hreal

/-- **Local Bloch bound.**  For pairwise anticommuting Hermitian
involutions `X, Y, Z` detected by a nonzero orthogonal projector
`P`, the three detection scalars are real and their squares sum to
at most one. -/
theorem bloch_bound {P X Y Z : E →L[ℂ] E} {cX cY cZ : ℂ}
    (hP : P ≠ 0) (hPstar : star P = P) (hPP : P * P = P)
    (hXstar : star X = X) (hYstar : star Y = Y) (hZstar : star Z = Z)
    (hXX : X * X = 1) (hYY : Y * Y = 1) (hZZ : Z * Z = 1)
    (hXY : X * Y + Y * X = 0) (hXZ : X * Z + Z * X = 0)
    (hYZ : Y * Z + Z * Y = 0)
    (hdetX : P * X * P = cX • P) (hdetY : P * Y * P = cY • P)
    (hdetZ : P * Z * P = cZ • P) :
    cX.im = 0 ∧ cY.im = 0 ∧ cZ.im = 0 ∧
      cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2 ≤ 1 := by
  obtain ⟨v, hv, hvnorm⟩ := exists_unit_fixed hP hPP
  obtain ⟨hexpX, himX⟩ :=
    expectation_eq_of_detects hPstar hXstar hdetX hv hvnorm
  obtain ⟨hexpY, himY⟩ :=
    expectation_eq_of_detects hPstar hYstar hdetY hv hvnorm
  obtain ⟨hexpZ, himZ⟩ :=
    expectation_eq_of_detects hPstar hZstar hdetZ hv hvnorm
  refine ⟨himX, himY, himZ, ?_⟩
  set a : ℝ := cX.re with ha
  set b : ℝ := cY.re with hb
  set d : ℝ := cZ.re with hd
  set s : ℝ := a ^ 2 + b ^ 2 + d ^ 2 with hs
  have hcX : cX = a := by
    rw [ha]; exact (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr himX)).symm
  have hcY : cY = b := by
    rw [hb]; exact (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr himY)).symm
  have hcZ : cZ = d := by
    rw [hd]; exact (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr himZ)).symm
  set B : E →L[ℂ] E := (a : ℂ) • X + (b : ℂ) • Y + (d : ℂ) • Z with hB
  have hBstar : star B = B := by
    simp [hB, hXstar, hYstar, hZstar]
  have hYX : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_right hXY
  have hZX : Z * X = -(X * Z) := eq_neg_of_add_eq_zero_right hXZ
  have hZY : Z * Y = -(Y * Z) := eq_neg_of_add_eq_zero_right hYZ
  have hBB : B * B = (s : ℂ) • (1 : E →L[ℂ] E) := by
    simp only [hB, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hXX, hYY, hZZ, hYX, hZX, hZY]
    rw [hs]
    push_cast
    module
  have hinnerB : inner ℂ v (B v) = (s : ℂ) := by
    simp only [hB, add_apply, smul_apply, inner_add_right,
      inner_smul_right, hexpX, hexpY, hexpZ, hcX, hcY, hcZ, hs]
    push_cast
    ring
  have hnormB : ‖B v‖ ^ 2 = s := by
    have h1 : inner ℂ (B v) (B v) = (s : ℂ) := by
      have h := adjoint_inner_right B v (B v)
      rw [← star_eq_adjoint, hBstar] at h
      rw [← h]
      have h2 : B (B v) = (s : ℂ) • v := by
        have h3 := congrFun (congrArg DFunLike.coe hBB) v
        simpa [mul_apply] using h3
      rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hvnorm]
      simp
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (B v)
    rw [h1] at h2
    simpa using h2.symm
  have hs_nonneg : 0 ≤ s := by
    rw [hs]; positivity
  have hcauchy : s ≤ ‖B v‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) v (B v)
    rw [hinnerB, hvnorm, one_mul] at h
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nonneg] at h
  have hsq : s ^ 2 ≤ s := by
    calc s ^ 2 ≤ ‖B v‖ ^ 2 :=
          pow_le_pow_left₀ hs_nonneg hcauchy 2
      _ = s := hnormB
  by_contra hgt
  push Not at hgt
  have : s < s ^ 2 := by
    calc s = s * 1 := (mul_one s).symm
      _ < s * s := by
          apply mul_lt_mul_of_pos_left hgt
          linarith
      _ = s ^ 2 := (pow_two s).symm
  linarith

/-- Each individual detection scalar has absolute value at most one. -/
theorem abs_re_le_one_of_bloch {a b d : ℝ}
    (h : a ^ 2 + b ^ 2 + d ^ 2 ≤ 1) : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |d| ≤ 1 := by
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a + 1),
      sq_nonneg (a - 1)]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg (b + 1),
      sq_nonneg (b - 1)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (d + 1),
      sq_nonneg (d - 1)]

#print axioms exists_unit_fixed
#print axioms expectation_eq_of_detects
#print axioms bloch_bound
#print axioms abs_re_le_one_of_bloch

end SevenQubitBlochBound
