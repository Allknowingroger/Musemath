import Mathlib.Tactic

/-!
Non-progress subcases for `buffered-m-curve-degree-four`
(Left to Solve chemistry iteration 21, entry 611; algebraic limit
cycles / CRN chaos cluster).

Own explicit definitions: a quartic
`h(x,y) = ∑_{i+j≤4} c_ij x^i y^j` is called *buffered* here when
every coefficient on the boundary of the Newton triangle
(`i = 0`, `j = 0`, or `i + j = 4`) is strictly positive; the three
interior coefficients `c₁₁, c₂₁, c₁₂` are unrestricted.  This does
**not** claim the posed problem (a quartic with four ovals and all
boundary coefficients positive; catalogue metadata: impossible in
degree 2, possible in degree 3, the known four-oval quartic has
negative coefficients at `x³y` and `xy³`), which is untouched.
Two-layer status caveat: this is a File/checker-not-ready entry, so
it cannot be settled on the desk, and a verified Lean subcase is
not a settlement of the posed chemistry problem.
-/

namespace BufferedQuarticSubcases

/-- Coefficients `c i j` of `x^i y^j`, `i + j ≤ 4`. -/
structure Coeffs where
  c00 : ℝ
  c10 : ℝ
  c01 : ℝ
  c20 : ℝ
  c11 : ℝ
  c02 : ℝ
  c30 : ℝ
  c21 : ℝ
  c12 : ℝ
  c03 : ℝ
  c40 : ℝ
  c31 : ℝ
  c22 : ℝ
  c13 : ℝ
  c04 : ℝ

/-- Evaluation of the quartic. -/
def eval (c : Coeffs) (x y : ℝ) : ℝ :=
  c.c00 + c.c10 * x + c.c01 * y + c.c20 * x ^ 2 + c.c11 * x * y
    + c.c02 * y ^ 2 + c.c30 * x ^ 3 + c.c21 * x ^ 2 * y
    + c.c12 * x * y ^ 2 + c.c03 * y ^ 3 + c.c40 * x ^ 4
    + c.c31 * x ^ 3 * y + c.c22 * x ^ 2 * y ^ 2 + c.c13 * x * y ^ 3
    + c.c04 * y ^ 4

/-- Buffered: all twelve Newton-triangle boundary coefficients are
strictly positive.  The interior coefficients `c₁₁, c₂₁, c₁₂` are
unrestricted. -/
def Buffered (c : Coeffs) : Prop :=
  0 < c.c00 ∧ 0 < c.c10 ∧ 0 < c.c01 ∧ 0 < c.c20 ∧ 0 < c.c02
    ∧ 0 < c.c30 ∧ 0 < c.c03 ∧ 0 < c.c40 ∧ 0 < c.c31 ∧ 0 < c.c22
    ∧ 0 < c.c13 ∧ 0 < c.c04

/-- Harnack's maximal oval count `M(n)` for a plane curve of
degree `n`. -/
def M (n : ℕ) : ℕ :=
  if Even n then (n - 1) * (n - 2) / 2 + 1 else (n - 1) * (n - 2) / 2

theorem M_values : M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 6 = 11 := by
  decide

/-- A buffered quartic is strictly positive on the positive
`x`-axis, so no oval in the positive quadrant touches that axis. -/
theorem eval_axis_x_pos (c : Coeffs) (h : Buffered c) {x : ℝ}
    (hx : 0 < x) : 0 < eval c x 0 := by
  obtain ⟨h00, h10, -, h20, -, h30, -, h40, -, -, -, -⟩ := h
  have key : eval c x 0
      = c.c00 + c.c10 * x + c.c20 * x ^ 2 + c.c30 * x ^ 3
        + c.c40 * x ^ 4 := by unfold eval; ring
  rw [key]; positivity

/-- A buffered quartic is strictly positive on the positive
`y`-axis. -/
theorem eval_axis_y_pos (c : Coeffs) (h : Buffered c) {y : ℝ}
    (hy : 0 < y) : 0 < eval c 0 y := by
  obtain ⟨h00, -, h01, -, h02, -, h03, -, -, -, -, h04⟩ := h
  have key : eval c 0 y
      = c.c00 + c.c01 * y + c.c02 * y ^ 2 + c.c03 * y ^ 3
        + c.c04 * y ^ 4 := by unfold eval; ring
  rw [key]; positivity

/-- The leading homogeneous part of a buffered quartic is strictly
positive in every positive direction, so the curve is bounded in
the positive quadrant. -/
theorem leading_pos (c : Coeffs) (h : Buffered c) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    0 < c.c40 * x ^ 4 + c.c31 * x ^ 3 * y + c.c22 * x ^ 2 * y ^ 2
      + c.c13 * x * y ^ 3 + c.c04 * y ^ 4 := by
  obtain ⟨-, -, -, -, -, -, -, h40, h31, h22, h13, h04⟩ := h
  positivity

/-- If the three interior coefficients are also nonnegative, a
buffered quartic is strictly positive throughout the positive
quadrant: it has no oval there at all. -/
theorem interior_nonneg_pos (c : Coeffs) (h : Buffered c)
    (h11 : 0 ≤ c.c11) (h21 : 0 ≤ c.c21) (h12 : 0 ≤ c.c12)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < eval c x y := by
  obtain ⟨h00, h10, h01, h20, h02, h30, h03, h40, h31, h22, h13,
    h04⟩ := h
  unfold eval
  positivity

/-- Hence a negative value in the positive quadrant (as every oval
there requires) forces at least one interior coefficient to be
strictly negative. -/
theorem interior_negative_necessary (c : Coeffs) (h : Buffered c)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hneg : eval c x y < 0) :
    c.c11 < 0 ∨ c.c21 < 0 ∨ c.c12 < 0 := by
  by_contra hcon
  have h11 : 0 ≤ c.c11 := not_lt.mp (fun hh => hcon (Or.inl hh))
  have h21 : 0 ≤ c.c21 :=
    not_lt.mp (fun hh => hcon (Or.inr (Or.inl hh)))
  have h12 : 0 ≤ c.c12 :=
    not_lt.mp (fun hh => hcon (Or.inr (Or.inr hh)))
  exact absurd (interior_nonneg_pos c h h11 h21 h12 hx hy)
    (not_lt.mpr hneg.le)

/-- A quadratic vanishing at three distinct points is zero. -/
theorem quad_three_roots {d0 d1 d2 r1 r2 r3 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (e1 : d0 + d1 * r1 + d2 * r1 ^ 2 = 0)
    (e2 : d0 + d1 * r2 + d2 * r2 ^ 2 = 0)
    (e3 : d0 + d1 * r3 + d2 * r3 ^ 2 = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have k12 : (r2 - r1) * (d1 + d2 * (r1 + r2)) = 0 := by
    linear_combination e2 - e1
  have k13 : (r3 - r1) * (d1 + d2 * (r1 + r3)) = 0 := by
    linear_combination e3 - e1
  have f12 : d1 + d2 * (r1 + r2) = 0 := by
    rcases mul_eq_zero.mp k12 with h | h
    · exact absurd (sub_eq_zero.mp h) (Ne.symm h12)
    · exact h
  have f13 : d1 + d2 * (r1 + r3) = 0 := by
    rcases mul_eq_zero.mp k13 with h | h
    · exact absurd (sub_eq_zero.mp h) (Ne.symm h13)
    · exact h
  have kd : d2 * (r2 - r3) = 0 := by linear_combination f12 - f13
  have hd2 : d2 = 0 := by
    rcases mul_eq_zero.mp kd with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) h23
  have hd1 : d1 = 0 := by rw [hd2] at f12; simpa using f12
  have hd0 : d0 = 0 := by rw [hd1, hd2] at e1; simpa using e1
  exact ⟨hd0, hd1, hd2⟩

/-- Factorisation data for a quartic with three distinct roots
`r₁, r₂, r₃`: writing `S₁, S₂, S₃` for their elementary symmetric
functions and `b = a₃ + a₄S₁`, the low coefficients are forced to
be `a₀ = -bS₃` and `a₁ = bS₂ - a₄S₃`. -/
theorem quartic_three_roots_coeffs {a0 a1 a2 a3 a4 r1 r2 r3 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (e1 : a0 + a1 * r1 + a2 * r1 ^ 2 + a3 * r1 ^ 3 + a4 * r1 ^ 4 = 0)
    (e2 : a0 + a1 * r2 + a2 * r2 ^ 2 + a3 * r2 ^ 3 + a4 * r2 ^ 4 = 0)
    (e3 : a0 + a1 * r3 + a2 * r3 ^ 2 + a3 * r3 ^ 3 + a4 * r3 ^ 4 = 0) :
    a0 = -(a3 + a4 * (r1 + r2 + r3)) * (r1 * r2 * r3)
      ∧ a1 = (a3 + a4 * (r1 + r2 + r3)) * (r1 * r2 + r1 * r3 + r2 * r3)
        - a4 * (r1 * r2 * r3) := by
  set b := a3 + a4 * (r1 + r2 + r3) with hb
  have d1 : (a0 + b * (r1 * r2 * r3))
      + (a1 - (b * (r1 * r2 + r1 * r3 + r2 * r3) - a4 * (r1 * r2 * r3))) * r1
      + (a2 - (a4 * (r1 * r2 + r1 * r3 + r2 * r3)
          - b * (r1 + r2 + r3))) * r1 ^ 2 = 0 := by
    linear_combination e1
  have d2 : (a0 + b * (r1 * r2 * r3))
      + (a1 - (b * (r1 * r2 + r1 * r3 + r2 * r3) - a4 * (r1 * r2 * r3))) * r2
      + (a2 - (a4 * (r1 * r2 + r1 * r3 + r2 * r3)
          - b * (r1 + r2 + r3))) * r2 ^ 2 = 0 := by
    linear_combination e2
  have d3 : (a0 + b * (r1 * r2 * r3))
      + (a1 - (b * (r1 * r2 + r1 * r3 + r2 * r3) - a4 * (r1 * r2 * r3))) * r3
      + (a2 - (a4 * (r1 * r2 + r1 * r3 + r2 * r3)
          - b * (r1 + r2 + r3))) * r3 ^ 2 = 0 := by
    linear_combination e3
  obtain ⟨g0, g1, -⟩ := quad_three_roots h12 h13 h23 d1 d2 d3
  constructor <;> linarith

/-- A quartic with `a₀, a₁, a₄ > 0` has no three distinct positive
roots (the sign pattern `+, +, ±, ±, +` allows at most two). -/
theorem no_three_pos_roots_a0_a1_a4 {a0 a1 a2 a3 a4 r1 r2 r3 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha4 : 0 < a4)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (e1 : a0 + a1 * r1 + a2 * r1 ^ 2 + a3 * r1 ^ 3 + a4 * r1 ^ 4 = 0)
    (e2 : a0 + a1 * r2 + a2 * r2 ^ 2 + a3 * r2 ^ 3 + a4 * r2 ^ 4 = 0)
    (e3 : a0 + a1 * r3 + a2 * r3 ^ 2 + a3 * r3 ^ 3 + a4 * r3 ^ 4 = 0) :
    False := by
  obtain ⟨g0, g1⟩ := quartic_three_roots_coeffs h12 h13 h23 e1 e2 e3
  set b := a3 + a4 * (r1 + r2 + r3) with hb
  have hS3 : 0 < r1 * r2 * r3 := by positivity
  have hS2 : 0 < r1 * r2 + r1 * r3 + r2 * r3 := by positivity
  have hbneg : b < 0 := by nlinarith [g0, ha0, hS3]
  nlinarith [g1, ha1, ha4, hS3, hS2, hbneg,
    mul_pos (neg_pos.mpr hbneg) hS2, mul_pos ha4 hS3]

/-- A quartic with `a₀, a₃, a₄ > 0` has no three distinct positive
roots (the sign pattern `+, ±, ±, +, +` allows at most two). -/
theorem no_three_pos_roots_a0_a3_a4 {a0 a1 a2 a3 a4 r1 r2 r3 : ℝ}
    (ha0 : 0 < a0) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (e1 : a0 + a1 * r1 + a2 * r1 ^ 2 + a3 * r1 ^ 3 + a4 * r1 ^ 4 = 0)
    (e2 : a0 + a1 * r2 + a2 * r2 ^ 2 + a3 * r2 ^ 3 + a4 * r2 ^ 4 = 0)
    (e3 : a0 + a1 * r3 + a2 * r3 ^ 2 + a3 * r3 ^ 3 + a4 * r3 ^ 4 = 0) :
    False := by
  obtain ⟨g0, -⟩ := quartic_three_roots_coeffs h12 h13 h23 e1 e2 e3
  have hS3 : 0 < r1 * r2 * r3 := by positivity
  have hbpos : 0 < a3 + a4 * (r1 + r2 + r3) := by positivity
  nlinarith [g0, ha0, hS3, hbpos, mul_pos hbpos hS3]

/-- No ray from the origin meets a buffered quartic in three
distinct points of the positive quadrant.  In particular two ovals
in the positive quadrant cannot lie on the same ray. -/
theorem ray_no_three_points (c : Coeffs) (h : Buffered c)
    {t x1 x2 x3 : ℝ} (ht : 0 < t)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : eval c x1 (t * x1) = 0) (e2 : eval c x2 (t * x2) = 0)
    (e3 : eval c x3 (t * x3) = 0) : False := by
  obtain ⟨h00, h10, h01, -, -, -, -, h40, h31, h22, hc13, h04⟩ := h
  have key : ∀ x : ℝ, eval c x (t * x)
      = c.c00 + (c.c10 + c.c01 * t) * x
        + (c.c20 + c.c11 * t + c.c02 * t ^ 2) * x ^ 2
        + (c.c30 + c.c21 * t + c.c12 * t ^ 2 + c.c03 * t ^ 3) * x ^ 3
        + (c.c40 + c.c31 * t + c.c22 * t ^ 2 + c.c13 * t ^ 3
            + c.c04 * t ^ 4) * x ^ 4 := by
    intro x; unfold eval; ring
  rw [key] at e1 e2 e3
  exact no_three_pos_roots_a0_a1_a4 h00 (by positivity) (by positivity)
    hx1 hx2 hx3 h12 h13 h23 e1 e2 e3

/-- No vertical line `x = x₀ > 0` meets a buffered quartic in
three distinct points with `y > 0`.  In particular the
`x`-projections of distinct negative regions in the positive
quadrant are disjoint. -/
theorem vertical_no_three_points (c : Coeffs) (h : Buffered c)
    {x0 y1 y2 y3 : ℝ} (hx0 : 0 < x0)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (e1 : eval c x0 y1 = 0) (e2 : eval c x0 y2 = 0)
    (e3 : eval c x0 y3 = 0) : False := by
  obtain ⟨h00, h10, h01, h20, -, h30, h03, h40, -, -, hc13, h04⟩ := h
  have key : ∀ y : ℝ, eval c x0 y
      = (c.c00 + c.c10 * x0 + c.c20 * x0 ^ 2 + c.c30 * x0 ^ 3
            + c.c40 * x0 ^ 4)
        + (c.c01 + c.c11 * x0 + c.c21 * x0 ^ 2 + c.c31 * x0 ^ 3) * y
        + (c.c02 + c.c12 * x0 + c.c22 * x0 ^ 2) * y ^ 2
        + (c.c03 + c.c13 * x0) * y ^ 3 + c.c04 * y ^ 4 := by
    intro y; unfold eval; ring
  rw [key] at e1 e2 e3
  exact no_three_pos_roots_a0_a3_a4 (by positivity) (by positivity) h04
    hy1 hy2 hy3 h12 h13 h23 e1 e2 e3

/-- No horizontal line `y = y₀ > 0` meets a buffered quartic in
three distinct points with `x > 0`.  In particular the
`y`-projections of distinct negative regions in the positive
quadrant are disjoint. -/
theorem horizontal_no_three_points (c : Coeffs) (h : Buffered c)
    {y0 x1 x2 x3 : ℝ} (hy0 : 0 < y0)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : eval c x1 y0 = 0) (e2 : eval c x2 y0 = 0)
    (e3 : eval c x3 y0 = 0) : False := by
  obtain ⟨h00, h10, h01, -, h02, h30, h03, h40, h31, -, -, h04⟩ := h
  have key : ∀ x : ℝ, eval c x y0
      = (c.c00 + c.c01 * y0 + c.c02 * y0 ^ 2 + c.c03 * y0 ^ 3
            + c.c04 * y0 ^ 4)
        + (c.c10 + c.c11 * y0 + c.c12 * y0 ^ 2 + c.c13 * y0 ^ 3) * x
        + (c.c20 + c.c21 * y0 + c.c22 * y0 ^ 2) * x ^ 2
        + (c.c30 + c.c31 * y0) * x ^ 3 + c.c40 * x ^ 4 := by
    intro x; unfold eval; ring
  rw [key] at e1 e2 e3
  exact no_three_pos_roots_a0_a3_a4 (by positivity) (by positivity) h40
    hx1 hx2 hx3 h12 h13 h23 e1 e2 e3

/-- An explicit buffered quartic with two separated negative
wells, found by numerical search and then rounded: boundary
coefficients are `52, 1/100, …, 13` (all positive), interior
coefficients `0, -15, -15`. -/
noncomputable def twoWell (x y : ℝ) : ℝ :=
  52 + (1 / 100) * (x + y + x ^ 2 + y ^ 2 + x ^ 3 + y ^ 3 + x ^ 4
      + y ^ 4 + x ^ 3 * y + x * y ^ 3)
    - 15 * (x ^ 2 * y + x * y ^ 2) + 13 * x ^ 2 * y ^ 2

theorem twoWell_neg_left : twoWell 1 3 < 0 := by
  unfold twoWell; norm_num

theorem twoWell_neg_right : twoWell 3 1 < 0 := by
  unfold twoWell; norm_num

/-- The diagonal is a positive barrier separating the two wells:
`twoWell t t > 0` for every `t > 0`.  So a buffered quartic can
have (at least) two separated negative regions in the positive
quadrant; four remains the open target. -/
theorem twoWell_diagonal_pos {t : ℝ} (ht : 0 < t) :
    0 < twoWell t t := by
  have hmain : 0 < 13 * t ^ 4 - 30 * t ^ 3 + 52 := by
    nlinarith [sq_nonneg (t ^ 2 - 2 * t), sq_nonneg (t - 2),
      sq_nonneg (t ^ 2 - 3), sq_nonneg (t ^ 2 - t - 1),
      sq_nonneg (2 * t ^ 2 - 3 * t)]
  unfold twoWell
  nlinarith [hmain, sq_nonneg t, sq_nonneg (t ^ 2), ht,
    mul_pos ht ht]

/-- The standard four-well quartic shadow
`((x-2)²-1)² + ((y-2)²-1)² - 1/2` is negative at the four centres
`(1,1), (1,3), (3,1), (3,3)` and positive at the saddle `(2,1)`:
four ovals are easy without the buffered sign condition. -/
noncomputable def fourWell (x y : ℝ) : ℝ :=
  ((x - 2) ^ 2 - 1) ^ 2 + ((y - 2) ^ 2 - 1) ^ 2 - 1 / 2

theorem fourWell_centres_neg :
    fourWell 1 1 < 0 ∧ fourWell 1 3 < 0 ∧ fourWell 3 1 < 0
      ∧ fourWell 3 3 < 0 := by
  unfold fourWell; norm_num

theorem fourWell_saddle_pos : 0 < fourWell 2 1 := by
  unfold fourWell; norm_num

/-- But its expansion has negative boundary coefficients: on the
`x`-axis it is `x⁴ - 8x³ + 22x² - 24x + 35/2`, so the coefficients
of `x` and `x³` are negative and it is not buffered.  This is the
tension in the posed problem. -/
theorem fourWell_axis_expansion (x : ℝ) :
    fourWell x 0 = x ^ 4 - 8 * x ^ 3 + 22 * x ^ 2 - 24 * x + 35 / 2 := by
  unfold fourWell; ring

/-- Coefficient count: a plane quartic has `15` monomials, of
which `12` lie on the Newton-triangle boundary and only `3` are
interior. -/
theorem coefficient_count : 15 = 12 + 3 ∧ M 4 = 4 ∧ M 6 = 11 := by
  norm_num [M]

/-- Scale arithmetic for the search: two wells found, four wanted,
Harnack maximum four in degree four and eleven in degree six. -/
theorem scale_window :
    (2 : ℕ) < 4 ∧ M 4 = 4 ∧ M 6 = 11 ∧ (12 : ℕ) + 3 = 15 := by
  norm_num [M]

theorem main_subcase :
    M 4 = 4 ∧ twoWell 1 3 < 0 ∧ twoWell 3 1 < 0
      ∧ (∀ t : ℝ, 0 < t → 0 < twoWell t t)
      ∧ fourWell 1 1 < 0 ∧ 0 < fourWell 2 1 := by
  exact ⟨M_values.2.2.1, twoWell_neg_left, twoWell_neg_right,
    fun t ht => twoWell_diagonal_pos ht, fourWell_centres_neg.1,
    fourWell_saddle_pos⟩

#print axioms M_values
#print axioms eval_axis_x_pos
#print axioms eval_axis_y_pos
#print axioms leading_pos
#print axioms interior_nonneg_pos
#print axioms interior_negative_necessary
#print axioms quad_three_roots
#print axioms quartic_three_roots_coeffs
#print axioms no_three_pos_roots_a0_a1_a4
#print axioms no_three_pos_roots_a0_a3_a4
#print axioms ray_no_three_points
#print axioms vertical_no_three_points
#print axioms horizontal_no_three_points
#print axioms twoWell_neg_left
#print axioms twoWell_neg_right
#print axioms twoWell_diagonal_pos
#print axioms fourWell_centres_neg
#print axioms fourWell_saddle_pos
#print axioms fourWell_axis_expansion
#print axioms coefficient_count
#print axioms scale_window
#print axioms main_subcase

end BufferedQuarticSubcases
