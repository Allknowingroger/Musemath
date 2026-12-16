import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Smoluchowski coagulation: exact kernel and weak moment identities

Iteration 41 exact subcase for
`smoluchowski-self-similar-uniqueness`.  Explicitly non-progress:
nothing here proves existence or uniqueness of a self-similar profile
for any kernel.  What is proved, sorry-free, is

* symmetry, positivity and homogeneity of the general kernel
  `K x y = x^α * y^β + x^β * y^α` (real powers, `x, y, t > 0`);
* for the concrete target kernel of the brief,
  `K x y = √(x/y) + √(y/x)` (homogeneity `0`): `K x x = 2`,
  `2 ≤ K x y` with equality iff `x = y`, and scale invariance;
* the finite weak-form moment identity for a symmetric discrete
  kernel: with `D φ = ∑ i, ∑ j, (φ (m i + m j) - φ (m i) - φ (m j))
  * κ i j * f i * f j`, one has
  `D φ = ∑ i, ∑ j, φ (m i + m j) * κ i j * f i * f j
         - 2 * ∑ i, ∑ j, φ (m i) * κ i j * f i * f j`;
  in particular `D id = 0` (mass conservation in weak form) and
  `D (fun _ => 1) = -∑ i, ∑ j, κ i j * f i * f j`
  (particle-number decay in weak form).
-/

namespace Smoluchowski41

open Finset Real

/-- The general homogeneous kernel of the brief. -/
noncomputable def genKernel (α β x y : ℝ) : ℝ :=
  x ^ α * y ^ β + x ^ β * y ^ α

theorem genKernel_comm (α β x y : ℝ) :
    genKernel α β x y = genKernel α β y x := by
  unfold genKernel; ring

theorem genKernel_pos {α β x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < genKernel α β x y := by
  unfold genKernel
  positivity

/-- Homogeneity of degree `α + β`. -/
theorem genKernel_homogeneous {α β t x y : ℝ} (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) :
    genKernel α β (t * x) (t * y) = t ^ (α + β) * genKernel α β x y := by
  unfold genKernel
  rw [Real.mul_rpow ht.le hx.le, Real.mul_rpow ht.le hy.le,
    Real.mul_rpow ht.le hx.le, Real.mul_rpow ht.le hy.le,
    Real.rpow_add ht]
  ring

/-- The concrete target kernel `√(x/y) + √(y/x)` of the brief. -/
noncomputable def targetKernel (x y : ℝ) : ℝ :=
  Real.sqrt (x / y) + Real.sqrt (y / x)

theorem targetKernel_comm (x y : ℝ) :
    targetKernel x y = targetKernel y x := by
  unfold targetKernel; ring

theorem targetKernel_self {x : ℝ} (hx : 0 < x) :
    targetKernel x x = 2 := by
  unfold targetKernel
  rw [div_self hx.ne', Real.sqrt_one]
  norm_num

/-- Scale invariance: the target kernel is homogeneous of degree `0`. -/
theorem targetKernel_scale {t x y : ℝ} (ht : 0 < t) :
    targetKernel (t * x) (t * y) = targetKernel x y := by
  unfold targetKernel
  rw [mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne']

private theorem sqrt_mul_sqrt_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x / y) * Real.sqrt (y / x) = 1 := by
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ x / y)]
  rw [div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero hy.ne' hx.ne') |>.mpr (mul_comm x y),
    Real.sqrt_one]

/-- The target kernel is at least the constant kernel `2`. -/
theorem two_le_targetKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ targetKernel x y := by
  unfold targetKernel
  set a := Real.sqrt (x / y) with ha
  set b := Real.sqrt (y / x) with hb
  have hab : a * b = 1 := sqrt_mul_sqrt_inv hx hy
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have h : (a - b) ^ 2 + 4 * (a * b) ≤ (a + b) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  rw [hab] at h
  have h2 : (2:ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_sq (by positivity : (0:ℝ) ≤ a + b)] at h3
  exact h3

/-- Equality in `2 ≤ K x y` holds iff `x = y`. -/
theorem targetKernel_eq_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    targetKernel x y = 2 ↔ x = y := by
  constructor
  · intro h
    set a := Real.sqrt (x / y) with ha
    set b := Real.sqrt (y / x) with hb
    have hab : a * b = 1 := sqrt_mul_sqrt_inv hx hy
    have hsum : a + b = 2 := h
    have hdiff : (a - b) ^ 2 = 0 := by nlinarith [hsum, hab]
    have hab2 : a = b := by
      have : a - b = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hdiff
      linarith
    have hsq : x / y = y / x := by
      have h1 : a ^ 2 = x / y := by
        rw [ha, Real.sq_sqrt (by positivity)]
      have h2 : b ^ 2 = y / x := by
        rw [hb, Real.sq_sqrt (by positivity)]
      rw [← h1, ← h2, hab2]
    have hxy : x * x = y * y := by
      field_simp at hsq
      linarith [hsq]
    have : (x - y) * (x + y) = 0 := by nlinarith [hxy]
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  · intro h; subst h; exact targetKernel_self hx

/-- Finite weak-form moment production for a symmetric discrete kernel. -/
noncomputable def momentProduction {n : ℕ} (κ : Fin n → Fin n → ℝ)
    (m f : Fin n → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, (φ (m i + m j) - φ (m i) - φ (m j)) * κ i j * f i * f j

/-- Weak-form identity: symmetry of `κ` collapses the two loss terms. -/
theorem momentProduction_eq {n : ℕ} {κ : Fin n → Fin n → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (m f : Fin n → ℝ) (φ : ℝ → ℝ) :
    momentProduction κ m f φ
      = (∑ i, ∑ j, φ (m i + m j) * κ i j * f i * f j)
        - 2 * ∑ i, ∑ j, φ (m i) * κ i j * f i * f j := by
  have hswap : (∑ i, ∑ j, φ (m j) * κ i j * f i * f j)
      = ∑ i, ∑ j, φ (m i) * κ i j * f i * f j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hκ j i]; ring
  have hsplit : momentProduction κ m f φ
      = (∑ i, ∑ j, φ (m i + m j) * κ i j * f i * f j)
        - (∑ i, ∑ j, φ (m i) * κ i j * f i * f j)
        - (∑ i, ∑ j, φ (m j) * κ i j * f i * f j) := by
    unfold momentProduction
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hswap]
  ring

/-- Mass conservation in weak form: `φ = id` produces nothing. -/
theorem momentProduction_id {n : ℕ} {κ : Fin n → Fin n → ℝ}
    (_hκ : ∀ i j, κ i j = κ j i) (m f : Fin n → ℝ) :
    momentProduction κ m f id = 0 := by
  unfold momentProduction
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp

/-- Particle-number decay in weak form: `φ = 1`. -/
theorem momentProduction_const_one {n : ℕ} (κ : Fin n → Fin n → ℝ)
    (m f : Fin n → ℝ) :
    momentProduction κ m f (fun _ => 1)
      = -∑ i, ∑ j, κ i j * f i * f j := by
  unfold momentProduction
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms genKernel_comm
#print axioms genKernel_pos
#print axioms genKernel_homogeneous
#print axioms targetKernel_comm
#print axioms targetKernel_self
#print axioms targetKernel_scale
#print axioms two_le_targetKernel
#print axioms targetKernel_eq_two_iff
#print axioms momentProduction_eq
#print axioms momentProduction_id
#print axioms momentProduction_const_one

end Smoluchowski41
