import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The elementary frame of the refined BMV lower bound

Explicitly non-progress subcase of
`refined-bmv-general-lower-bound`: the conjectured inequality
`A_{n,m}(e^H, e^K) ≥ Tr (e^(nH + mK))` for general positive
`n, m` and Hermitian `H, K` is untouched.

What is proved here is the elementary frame around that question:
for Hermitian `H`, the matrix exponential `exp H` is Hermitian
and positive semidefinite (via
`exp H = (exp (H/2))ᴴ * exp (H/2)`), its trace is real and
nonnegative, the `(1,1)` word average
`(Re Tr (e^H e^K) + Re Tr (e^K e^H)) / 2` equals
`Re Tr (e^H e^K)` and is nonnegative, and in the commuting case
`e^H e^K = exp (H + K)`, so the `(1,1)` average equals
`Tr (exp (H + K))` exactly.
-/

namespace RefinedBMV

open Matrix NormedSpace
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]
variable {H K : Matrix d d ℂ}

/-- The exponential of a Hermitian matrix is Hermitian. -/
theorem exp_isHermitian (hH : H.IsHermitian) : (exp H).IsHermitian :=
  hH.exp

/-- `exp H = (exp (H/2))ᴴ * exp (H/2)` for Hermitian `H`. -/
theorem exp_eq_conjTranspose_mul_self_half (hH : H.IsHermitian) :
    exp H = (exp ((1 / 2 : ℝ) • H))ᴴ * exp ((1 / 2 : ℝ) • H) := by
  have hhalf : ((1 / 2 : ℝ) • H).IsHermitian :=
    hH.smul (by simp [IsSelfAdjoint])
  have hsum : (1 / 2 : ℝ) • H + (1 / 2 : ℝ) • H = H := by
    rw [← add_smul]
    norm_num
  calc exp H = exp ((1 / 2 : ℝ) • H + (1 / 2 : ℝ) • H) := by rw [hsum]
    _ = exp ((1 / 2 : ℝ) • H) * exp ((1 / 2 : ℝ) • H) :=
        Matrix.exp_add_of_commute _ _ (Commute.refl _)
    _ = (exp ((1 / 2 : ℝ) • H))ᴴ * exp ((1 / 2 : ℝ) • H) := by
        rw [hhalf.exp.eq]

/-- The exponential of a Hermitian matrix is positive semidefinite. -/
theorem exp_posSemidef (hH : H.IsHermitian) : (exp H).PosSemidef := by
  rw [exp_eq_conjTranspose_mul_self_half hH]
  exact posSemidef_conjTranspose_mul_self _

/-- The trace of `exp H` for Hermitian `H` is real. -/
theorem exp_trace_im (hH : H.IsHermitian) : (exp H).trace.im = 0 := by
  have h := congr_arg Matrix.trace hH.exp.eq
  rw [trace_conjTranspose] at h
  have : star (exp H).trace = (exp H).trace := h
  simp only [Complex.star_def] at this
  have him := congr_arg Complex.im this
  simp at him
  linarith

/-- The trace of `exp H` for Hermitian `H` is nonnegative. -/
theorem exp_trace_re_nonneg (hH : H.IsHermitian) :
    0 ≤ (exp H).trace.re := by
  have h := (exp_posSemidef hH).trace_nonneg
  exact Complex.le_def.mp h |>.1

/-- The `(1,1)` word average of the refined BMV definition. -/
noncomputable def avg11 (H K : Matrix d d ℂ) : ℝ :=
  ((exp H * exp K).trace.re + (exp K * exp H).trace.re) / 2

/-- The two `(1,1)` words have the same trace, so the average
collapses to a single term. -/
theorem avg11_eq (H K : Matrix d d ℂ) :
    avg11 H K = (exp H * exp K).trace.re := by
  unfold avg11
  rw [trace_mul_comm (exp K) (exp H)]
  ring

/-- The `(1,1)` word average is nonnegative for Hermitian `H, K`:
it is the trace of a product of two positive semidefinite
matrices. -/
theorem avg11_nonneg (hH : H.IsHermitian) (hK : K.IsHermitian) :
    0 ≤ avg11 H K := by
  rw [avg11_eq, exp_eq_conjTranspose_mul_self_half hH]
  set C := exp ((1 / 2 : ℝ) • H) with hC
  have htrace : (Cᴴ * C * exp K).trace = (C * exp K * Cᴴ).trace := by
    rw [show Cᴴ * C * exp K = Cᴴ * (C * exp K) by rw [Matrix.mul_assoc],
      trace_mul_comm Cᴴ (C * exp K), Matrix.mul_assoc]
  rw [htrace]
  have hpsd : (C * exp K * Cᴴ).PosSemidef :=
    (exp_posSemidef hK).mul_mul_conjTranspose_same C
  exact Complex.le_def.mp hpsd.trace_nonneg |>.1

/-- In the commuting case the `(1,1)` average equals
`Tr (exp (H + K))` exactly, so the conjectured lower bound holds
with equality for `n = m = 1` and commuting `H, K`. -/
theorem avg11_eq_trace_exp_add_of_commute (_hH : H.IsHermitian)
    (_hK : K.IsHermitian) (hcomm : Commute H K) :
    avg11 H K = (exp (H + K)).trace.re := by
  rw [avg11_eq, Matrix.exp_add_of_commute H K hcomm]

#print axioms exp_posSemidef
#print axioms exp_trace_re_nonneg
#print axioms avg11_eq
#print axioms avg11_nonneg
#print axioms avg11_eq_trace_exp_add_of_commute

end RefinedBMV
