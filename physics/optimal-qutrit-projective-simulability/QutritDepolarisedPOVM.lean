import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Depolarising a qutrit POVM at the conjectured visibility

Explicitly non-progress subcase of
`optimal-qutrit-projective-simulability`: whether every qutrit POVM
becomes projective-simulable at visibility
`c = (1 + 4 cos (π / 9)) / 6` is untouched.

What is proved here is the elementary frame around that question:
the constant satisfies `(1 + 2√3) / 6 < c < 5 / 6` (hence
`0 < c < 1`), and for any finite family of positive semidefinite
`3 × 3` complex matrices summing to the identity, the depolarised
effects `c • Eₐ + ((1 - c) * (Tr Eₐ).re / 3) • I₃` are again
positive semidefinite, have the same trace as `Eₐ`, and sum to
`I₃`; i.e. depolarisation at visibility `c` sends qutrit POVMs to
qutrit POVMs.
-/

namespace QutritDepol

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-- The conjectured optimal visibility `c = (1 + 4 cos (π / 9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

theorem cos_pi_div_nine_gt : Real.sqrt 3 / 2 < Real.cos (Real.pi / 9) := by
  have h1 : Real.pi / 9 < Real.pi / 6 := by
    have := Real.pi_pos
    linarith
  have h2 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 9) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) h1
  rwa [Real.cos_pi_div_six] at h2

theorem cos_pi_div_nine_lt_one : Real.cos (Real.pi / 9) < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (show Real.pi / 9 ≤ Real.pi by linarith [Real.pi_pos])
    (show (0:ℝ) < Real.pi / 9 by linarith [Real.pi_pos])
  simpa using h

theorem c_bounds : (1 + 2 * Real.sqrt 3) / 6 < c ∧ c < 5 / 6 := by
  constructor
  · unfold c
    have h := cos_pi_div_nine_gt
    linarith
  · unfold c
    have h := cos_pi_div_nine_lt_one
    linarith

theorem c_pos : 0 < c := by
  have h := c_bounds.1
  have h3 : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  linarith

theorem c_lt_one : c < 1 := by linarith [c_bounds.2]

/-- Depolarisation of a qutrit effect at visibility `v`, as in the
brief: `v E + (1 - v) (Tr E / 3) I₃` (trace of a positive
semidefinite effect is a nonnegative real). -/
noncomputable def depol (v : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  v • E + ((1 - v) * (E.trace.re / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem trace_re_nonneg {E : Matrix (Fin 3) (Fin 3) ℂ}
    (hE : E.PosSemidef) : 0 ≤ E.trace.re :=
  (Complex.le_def.mp hE.trace_nonneg).1

theorem trace_im_eq_zero {E : Matrix (Fin 3) (Fin 3) ℂ}
    (hE : E.PosSemidef) : E.trace.im = 0 :=
  (Complex.le_def.mp hE.trace_nonneg).2.symm

theorem depol_posSemidef {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {E : Matrix (Fin 3) (Fin 3) ℂ} (hE : E.PosSemidef) :
    (depol v E).PosSemidef := by
  have htr := trace_re_nonneg hE
  rw [← Matrix.nonneg_iff_posSemidef] at hE ⊢
  apply add_nonneg (smul_nonneg hv0 hE)
  apply smul_nonneg _ zero_le_one
  exact mul_nonneg (sub_nonneg.mpr hv1)
    (div_nonneg htr (by norm_num))

theorem depol_trace {v : ℝ} {E : Matrix (Fin 3) (Fin 3) ℂ}
    (hE : E.PosSemidef) : (depol v E).trace = E.trace := by
  have him := trace_im_eq_zero hE
  have htr : E.trace = (E.trace.re : ℂ) := by
    rw [← Complex.re_add_im E.trace, him]
    simp
  simp only [depol, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  rw [htr]
  simp only [Complex.ofReal_re, Complex.real_smul]
  push_cast
  ring

/-- Depolarising every effect of a qutrit POVM at visibility `c`
again gives a POVM: effects positive semidefinite, traces
preserved, sum the identity. -/
theorem depol_povm {ι : Type*} (s : Finset ι)
    (E : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : ∀ a ∈ s, (E a).PosSemidef)
    (hsum : ∑ a ∈ s, E a = 1) :
    (∀ a ∈ s, (depol c (E a)).PosSemidef) ∧
    (∀ a ∈ s, (depol c (E a)).trace = (E a).trace) ∧
    ∑ a ∈ s, depol c (E a) = 1 := by
  refine ⟨fun a ha => depol_posSemidef c_pos.le c_lt_one.le (hE a ha),
    fun a ha => depol_trace (hE a ha), ?_⟩
  have htr_sum : ∑ a ∈ s, (E a).trace.re = 3 := by
    have h := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
    have hcast : ((∑ a ∈ s, (E a).trace.re : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
      push_cast
      calc ∑ a ∈ s, ((E a).trace.re : ℂ) = ∑ a ∈ s, (E a).trace := by
            apply Finset.sum_congr rfl
            intro a ha
            have him := trace_im_eq_zero (hE a ha)
            rw [← Complex.re_add_im (E a).trace, him]
            simp
        _ = 3 := by rw [h]; norm_num
    exact_mod_cast hcast
  have hk : ∑ a ∈ s, (1 - c) * ((E a).trace.re / 3) = 1 - c := by
    rw [← Finset.mul_sum]
    have : ∑ a ∈ s, (E a).trace.re / 3 = 1 := by
      rw [← Finset.sum_div, htr_sum]
      norm_num
    rw [this, mul_one]
  calc ∑ a ∈ s, depol c (E a)
      = c • (∑ a ∈ s, E a)
        + (∑ a ∈ s, (1 - c) * ((E a).trace.re / 3)) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rfl
    _ = 1 := by
        rw [hsum, hk]
        module

#print axioms c_bounds
#print axioms depol_posSemidef
#print axioms depol_trace
#print axioms depol_povm

end QutritDepol
