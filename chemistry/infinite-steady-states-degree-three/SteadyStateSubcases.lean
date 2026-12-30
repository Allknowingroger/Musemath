import Mathlib.Tactic

/-!
# Infinite steady states, degree three: subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`infinite-steady-states-degree-three` (catalogue title: "Infinitely
many steady states in a weakly reversible system of degree three").
The exact desk statement was not extracted (desk `steps_paused`, no
lease), so no claim is made about the posed problem: whatever extra
constraints it carries (species count, stoichiometric class,
isolation, deficiency, a named system) are untouched here.

The shadow studied is the weakly reversible termolecular pair
`2A + B ⇌ A + 2B` with mass-action rates `k₁, k₂`, whose
`x`-equation is `x' = k₂ x y² - k₁ x² y = x y (k₂ y - k₁ x)` and
`y' = -x'`.  Its positive steady states form the line `k₂ y = k₁ x`,
meeting each stoichiometric class `x + y = c` exactly once.  A
three-species cyclic analogue and general reversible-pair shadows
are included.  These are elementary subcases only.
-/

namespace SteadyStateSubcases

/-- `x`-component of the field for `2A + B ⇌ A + 2B`, rates `k₁, k₂`. -/
def fieldX (k₁ k₂ x y : ℝ) : ℝ := x * y * (k₂ * y - k₁ * x)

/-- `y`-component: the negative of the `x`-component. -/
def fieldY (k₁ k₂ x y : ℝ) : ℝ := -fieldX k₁ k₂ x y

/-- The field is the difference of the two mass-action monomials. -/
theorem fieldX_eq_monomials (k₁ k₂ x y : ℝ) :
    fieldX k₁ k₂ x y = k₂ * x * y ^ 2 - k₁ * x ^ 2 * y := by
  unfold fieldX; ring

/-- Both complexes have total degree three. -/
theorem complex_degrees : 2 + 1 = 3 ∧ 1 + 2 = 3 := ⟨rfl, rfl⟩

/-- Conservation: the two components sum to zero. -/
theorem field_sum_zero (k₁ k₂ x y : ℝ) :
    fieldX k₁ k₂ x y + fieldY k₁ k₂ x y = 0 := by
  unfold fieldY; ring

/-- Homogeneity of degree three. -/
theorem fieldX_smul (k₁ k₂ t x y : ℝ) :
    fieldX k₁ k₂ (t * x) (t * y) = t ^ 3 * fieldX k₁ k₂ x y := by
  unfold fieldX; ring

/-- Steady states form a cone: scaling a steady state stays steady. -/
theorem steady_smul {k₁ k₂ x y : ℝ} (h : fieldX k₁ k₂ x y = 0) (t : ℝ) :
    fieldX k₁ k₂ (t * x) (t * y) = 0 := by
  rw [fieldX_smul, h, mul_zero]

/-- The coordinate axes are steady (boundary steady states). -/
theorem steady_axes (k₁ k₂ x y : ℝ) :
    fieldX k₁ k₂ 0 y = 0 ∧ fieldX k₁ k₂ x 0 = 0 := by
  constructor <;> simp [fieldX]

/-- Positive steady states are exactly the line `k₂ y = k₁ x`. -/
theorem steady_iff {k₁ k₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fieldX k₁ k₂ x y = 0 ↔ k₂ * y = k₁ * x := by
  unfold fieldX
  constructor
  · intro h
    have hxy : x * y ≠ 0 := mul_ne_zero (ne_of_gt hx) (ne_of_gt hy)
    have := (mul_eq_zero.mp h).resolve_left hxy
    linarith [this]
  · intro h
    have : k₂ * y - k₁ * x = 0 := by linarith [h]
    rw [this, mul_zero]

/-- Every point of the parametrised line is steady. -/
theorem line_steady (k₁ k₂ t : ℝ) :
    fieldX k₁ k₂ (k₂ * t) (k₁ * t) = 0 := by
  unfold fieldX; ring

/-- The line points are positive for positive rates and parameter. -/
theorem line_positive {k₁ k₂ t : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (ht : 0 < t) : 0 < k₂ * t ∧ 0 < k₁ * t :=
  ⟨mul_pos h₂ ht, mul_pos h₁ ht⟩

/-- Distinct parameters give distinct steady states when `k₂ ≠ 0`:
there are infinitely many positive steady states in this shadow. -/
theorem line_injective {k₁ k₂ : ℝ} (h₂ : k₂ ≠ 0) :
    Function.Injective (fun t : ℝ => (k₂ * t, k₁ * t)) := by
  intro a b hab
  have h := congrArg Prod.fst hab
  simp only at h
  exact mul_left_cancel₀ h₂ h

/-- No steady state on the line is isolated along it. -/
theorem line_not_isolated (k₁ k₂ t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, s ≠ t ∧ |s - t| < ε ∧ fieldX k₁ k₂ (k₂ * s) (k₁ * s) = 0 := by
  refine ⟨t + ε / 2, by intro h; linarith, ?_, line_steady k₁ k₂ _⟩
  rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by positivity)]
  linarith

/-- Sign of the field off the steady line, in the positive quadrant. -/
theorem field_sign {k₁ k₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (k₁ * x < k₂ * y → 0 < fieldX k₁ k₂ x y) ∧
    (k₂ * y < k₁ * x → fieldX k₁ k₂ x y < 0) := by
  constructor <;> intro h <;> unfold fieldX
  · apply mul_pos (mul_pos hx hy); linarith
  · have : k₂ * y - k₁ * x < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos hx hy) this

/-- Ratio form of the positive steady line. -/
theorem steady_ratio {k₁ k₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₂ : k₂ ≠ 0) (h : fieldX k₁ k₂ x y = 0) : y / x = k₁ / k₂ := by
  have hline := (steady_iff hx hy).mp h
  field_simp
  linarith [hline]

/-- The steady line meets the stoichiometric class `x + y = c` at
exactly one point (for `k₁ + k₂ ≠ 0`). -/
theorem class_intersection_unique {k₁ k₂ x y c : ℝ}
    (hsum : k₁ + k₂ ≠ 0) (hclass : x + y = c) (hline : k₂ * y = k₁ * x) :
    x = k₂ * c / (k₁ + k₂) ∧ y = k₁ * c / (k₁ + k₂) := by
  have hx : x * (k₁ + k₂) = k₂ * c := by linear_combination k₂ * hclass - hline
  have hy : y * (k₁ + k₂) = k₁ * c := by linear_combination k₁ * hclass + hline
  constructor <;> field_simp <;> linarith [hx, hy]

/-- That class point indeed lies on the class and is steady. -/
theorem class_point {k₁ k₂ c : ℝ} (hsum : k₁ + k₂ ≠ 0) :
    k₂ * c / (k₁ + k₂) + k₁ * c / (k₁ + k₂) = c ∧
    fieldX k₁ k₂ (k₂ * c / (k₁ + k₂)) (k₁ * c / (k₁ + k₂)) = 0 := by
  constructor
  · field_simp; ring
  · unfold fieldX; field_simp; ring

/-- Partial derivatives of `fieldX` (as explicit formulas). -/
def dXdx (k₁ k₂ x y : ℝ) : ℝ := k₂ * y ^ 2 - 2 * k₁ * x * y
def dXdy (k₁ k₂ x y : ℝ) : ℝ := 2 * k₂ * x * y - k₁ * x ^ 2

/-- Jacobian determinant of the planar field is identically zero
(rows are negatives), so no steady state is hyperbolic. -/
theorem jacobian_det_zero (k₁ k₂ x y : ℝ) :
    dXdx k₁ k₂ x y * (-dXdy k₁ k₂ x y)
      - dXdy k₁ k₂ x y * (-dXdx k₁ k₂ x y) = 0 := by ring

/-- Jacobian trace on the steady line is `-k₁ k₂ (k₁ + k₂) t²`. -/
theorem jacobian_trace_line (k₁ k₂ t : ℝ) :
    dXdx k₁ k₂ (k₂ * t) (k₁ * t) - dXdy k₁ k₂ (k₂ * t) (k₁ * t)
      = -k₁ * k₂ * (k₁ + k₂) * t ^ 2 := by
  unfold dXdx dXdy; ring

/-- Hence the transverse direction is attracting for positive rates
and nonzero parameter: trace negative, determinant zero. -/
theorem jacobian_trace_neg {k₁ k₂ t : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (ht : t ≠ 0) :
    dXdx k₁ k₂ (k₂ * t) (k₁ * t) - dXdy k₁ k₂ (k₂ * t) (k₁ * t) < 0 := by
  rw [jacobian_trace_line]
  have hpos : 0 < k₁ * k₂ * (k₁ + k₂) * t ^ 2 :=
    mul_pos (mul_pos (mul_pos h₁ h₂) (by linarith)) (sq_pos_of_ne_zero ht)
  linarith

/-- General reversible pair shadow: if the two monomial fluxes are
equal (detailed balance), every stoichiometric component vanishes. -/
theorem detailed_balance_steady (a b : ℝ) {m₁ m₂ : ℝ} (h : m₁ = m₂) :
    a * (m₁ - m₂) = 0 ∧ b * (m₁ - m₂) = 0 := by
  rw [h]; simp

/-- Conversely, a nonzero stoichiometric component forces flux
equality at a steady state of a single reversible pair. -/
theorem steady_flux_eq {a m₁ m₂ : ℝ} (ha : a ≠ 0)
    (h : a * (m₁ - m₂) = 0) : m₁ = m₂ := by
  have := (mul_eq_zero.mp h).resolve_left ha
  linarith [this]

/-- Deficiency of a single reversible pair: complexes minus linkage
classes minus stoichiometric rank is `2 - 1 - 1 = 0`. -/
theorem single_pair_deficiency : 2 - 1 - 1 = 0 := rfl

/-- Three-species cyclic analogue `2A+B⇌A+2B`, `2B+C⇌B+2C`,
`2C+A⇌C+2A` with equal rates: first component. -/
def cyclicX (x y z : ℝ) : ℝ := x * y * (y - x) - z * x * (x - z)
def cyclicY (x y z : ℝ) : ℝ := y * z * (z - y) - x * y * (y - x)
def cyclicZ (x y z : ℝ) : ℝ := z * x * (x - z) - y * z * (z - y)

/-- The cyclic field conserves total concentration. -/
theorem cyclic_sum_zero (x y z : ℝ) :
    cyclicX x y z + cyclicY x y z + cyclicZ x y z = 0 := by
  unfold cyclicX cyclicY cyclicZ; ring

/-- The diagonal ray is steady for the cyclic system. -/
theorem cyclic_diagonal_steady (t : ℝ) :
    cyclicX t t t = 0 ∧ cyclicY t t t = 0 ∧ cyclicZ t t t = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cyclicX, cyclicY, cyclicZ]

/-- The cyclic field is homogeneous of degree three. -/
theorem cyclic_smul (t x y z : ℝ) :
    cyclicX (t * x) (t * y) (t * z) = t ^ 3 * cyclicX x y z := by
  unfold cyclicX; ring

/-- Scale arithmetic: monomial counts in two variables. -/
theorem scale_window :
    Nat.choose (3 + 2) 2 = 10 ∧ Nat.choose (3 + 1) 1 = 4 ∧
    2 + 1 = 3 ∧ (36 : ℕ) = Nat.choose 9 2 := by
  decide

/-- Main subcase bundle. -/
theorem main_subcase {k₁ k₂ : ℝ} (_h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    (∀ t : ℝ, fieldX k₁ k₂ (k₂ * t) (k₁ * t) = 0) ∧
    Function.Injective (fun t : ℝ => (k₂ * t, k₁ * t)) ∧
    (∀ x y : ℝ, fieldX k₁ k₂ x y + fieldY k₁ k₂ x y = 0) ∧
    2 - 1 - 1 = 0 :=
  ⟨fun t => line_steady k₁ k₂ t,
   line_injective (ne_of_gt h₂),
   fun x y => field_sum_zero k₁ k₂ x y,
   single_pair_deficiency⟩

end SteadyStateSubcases

#print axioms SteadyStateSubcases.fieldX_eq_monomials
#print axioms SteadyStateSubcases.complex_degrees
#print axioms SteadyStateSubcases.field_sum_zero
#print axioms SteadyStateSubcases.fieldX_smul
#print axioms SteadyStateSubcases.steady_smul
#print axioms SteadyStateSubcases.steady_axes
#print axioms SteadyStateSubcases.steady_iff
#print axioms SteadyStateSubcases.line_steady
#print axioms SteadyStateSubcases.line_positive
#print axioms SteadyStateSubcases.line_injective
#print axioms SteadyStateSubcases.line_not_isolated
#print axioms SteadyStateSubcases.field_sign
#print axioms SteadyStateSubcases.steady_ratio
#print axioms SteadyStateSubcases.class_intersection_unique
#print axioms SteadyStateSubcases.class_point
#print axioms SteadyStateSubcases.jacobian_det_zero
#print axioms SteadyStateSubcases.jacobian_trace_line
#print axioms SteadyStateSubcases.jacobian_trace_neg
#print axioms SteadyStateSubcases.detailed_balance_steady
#print axioms SteadyStateSubcases.steady_flux_eq
#print axioms SteadyStateSubcases.single_pair_deficiency
#print axioms SteadyStateSubcases.cyclic_sum_zero
#print axioms SteadyStateSubcases.cyclic_diagonal_steady
#print axioms SteadyStateSubcases.cyclic_smul
#print axioms SteadyStateSubcases.scale_window
#print axioms SteadyStateSubcases.main_subcase
