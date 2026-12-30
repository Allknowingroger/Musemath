import Mathlib.Tactic

/-!
Non-progress subcases for `chemical-m-curve-degree-six`
(Left to Solve chemistry iteration 22, entry 612; algebraic limit
cycles / CRN chaos cluster).

Own explicit definitions: a sextic
`h(x,y) = ∑_{i+j≤6} c_ij x^i y^j` is called *buffered* here when
every coefficient on the boundary of the Newton triangle
(`i = 0`, `j = 0`, or `i + j = 6`) is strictly positive; the ten
interior coefficients are unrestricted.  This does **not** claim
the posed problem (a degree-6 chemical curve with eleven ovals),
which is untouched.  Two-layer status caveat: this is a
File/checker-not-ready entry, so it cannot be settled on the desk,
and a verified Lean subcase is not a settlement of the posed
chemistry problem.  Disclosure: a catalogue `known` field for this
entry was seen in an earlier iteration to contain an explicit
degree-4 formula; it was not used or copied, and `known` fields
were not printed in this iteration.
-/

namespace ChemicalSexticSubcases

open Polynomial

/-- Evaluation of the sextic with coefficients `c i j` of `x^i y^j`. -/
def eval (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  c 0 0 + c 1 0 * x + c 0 1 * y
    + c 2 0 * x ^ 2 + c 1 1 * x * y + c 0 2 * y ^ 2
    + c 3 0 * x ^ 3 + c 2 1 * x ^ 2 * y + c 1 2 * x * y ^ 2
    + c 0 3 * y ^ 3
    + c 4 0 * x ^ 4 + c 3 1 * x ^ 3 * y + c 2 2 * x ^ 2 * y ^ 2
    + c 1 3 * x * y ^ 3 + c 0 4 * y ^ 4
    + c 5 0 * x ^ 5 + c 4 1 * x ^ 4 * y + c 3 2 * x ^ 3 * y ^ 2
    + c 2 3 * x ^ 2 * y ^ 3 + c 1 4 * x * y ^ 4 + c 0 5 * y ^ 5
    + c 6 0 * x ^ 6 + c 5 1 * x ^ 5 * y + c 4 2 * x ^ 4 * y ^ 2
    + c 3 3 * x ^ 3 * y ^ 3 + c 2 4 * x ^ 2 * y ^ 4
    + c 1 5 * x * y ^ 5 + c 0 6 * y ^ 6

/-- Buffered: all eighteen Newton-triangle boundary coefficients
are strictly positive.  The ten interior coefficients
`c₁₁, c₂₁, c₁₂, c₃₁, c₂₂, c₁₃, c₄₁, c₃₂, c₂₃, c₁₄` are
unrestricted. -/
def Buffered (c : ℕ → ℕ → ℝ) : Prop :=
  0 < c 0 0 ∧ 0 < c 1 0 ∧ 0 < c 0 1 ∧ 0 < c 2 0 ∧ 0 < c 0 2
    ∧ 0 < c 3 0 ∧ 0 < c 0 3 ∧ 0 < c 4 0 ∧ 0 < c 0 4
    ∧ 0 < c 5 0 ∧ 0 < c 0 5 ∧ 0 < c 6 0 ∧ 0 < c 5 1
    ∧ 0 < c 4 2 ∧ 0 < c 3 3 ∧ 0 < c 2 4 ∧ 0 < c 1 5
    ∧ 0 < c 0 6

/-- Harnack's maximal oval count `M(n)` for a plane curve of
degree `n`. -/
def M (n : ℕ) : ℕ :=
  if Even n then (n - 1) * (n - 2) / 2 + 1 else (n - 1) * (n - 2) / 2

theorem M_values : M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 6 = 11
    ∧ M 8 = 22 := by
  decide

/-- A buffered sextic is strictly positive on the positive
`x`-axis, so no oval in the positive quadrant touches that axis. -/
theorem eval_axis_x_pos (c : ℕ → ℕ → ℝ) (h : Buffered c) {x : ℝ}
    (hx : 0 < x) : 0 < eval c x 0 := by
  obtain ⟨h00, h10, -, h20, -, h30, -, h40, -, h50, -, h60, -,
    -, -, -, -, -⟩ := h
  have key : eval c x 0
      = c 0 0 + c 1 0 * x + c 2 0 * x ^ 2 + c 3 0 * x ^ 3
        + c 4 0 * x ^ 4 + c 5 0 * x ^ 5 + c 6 0 * x ^ 6 := by
    unfold eval; ring
  rw [key]; positivity

/-- A buffered sextic is strictly positive on the positive
`y`-axis. -/
theorem eval_axis_y_pos (c : ℕ → ℕ → ℝ) (h : Buffered c) {y : ℝ}
    (hy : 0 < y) : 0 < eval c 0 y := by
  obtain ⟨h00, -, h01, -, h02, -, h03, -, h04, -, h05, -, -,
    -, -, -, -, h06⟩ := h
  have key : eval c 0 y
      = c 0 0 + c 0 1 * y + c 0 2 * y ^ 2 + c 0 3 * y ^ 3
        + c 0 4 * y ^ 4 + c 0 5 * y ^ 5 + c 0 6 * y ^ 6 := by
    unfold eval; ring
  rw [key]; positivity

/-- The leading homogeneous part of a buffered sextic is strictly
positive in every positive direction, so the curve is bounded in
the positive quadrant. -/
theorem leading_pos (c : ℕ → ℕ → ℝ) (h : Buffered c) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    0 < c 6 0 * x ^ 6 + c 5 1 * x ^ 5 * y + c 4 2 * x ^ 4 * y ^ 2
      + c 3 3 * x ^ 3 * y ^ 3 + c 2 4 * x ^ 2 * y ^ 4
      + c 1 5 * x * y ^ 5 + c 0 6 * y ^ 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h60, h51, h42, h33,
    h24, h15, h06⟩ := h
  positivity

/-- If the ten interior coefficients are also nonnegative, a
buffered sextic is strictly positive throughout the positive
quadrant: it has no oval there at all. -/
theorem interior_nonneg_pos (c : ℕ → ℕ → ℝ) (h : Buffered c)
    (h11 : 0 ≤ c 1 1) (h21 : 0 ≤ c 2 1) (h12 : 0 ≤ c 1 2)
    (h31 : 0 ≤ c 3 1) (h22 : 0 ≤ c 2 2) (h13 : 0 ≤ c 1 3)
    (h41 : 0 ≤ c 4 1) (h32 : 0 ≤ c 3 2) (h23 : 0 ≤ c 2 3)
    (h14 : 0 ≤ c 1 4) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < eval c x y := by
  obtain ⟨h00, h10, h01, h20, h02, h30, h03, h40, h04, h50,
    h05, h60, h51, h42, h33, h24, h15, h06⟩ := h
  unfold eval
  positivity

/-- Hence a negative value in the positive quadrant (as every oval
there requires) forces at least one interior coefficient to be
strictly negative. -/
theorem interior_negative_necessary (c : ℕ → ℕ → ℝ)
    (h : Buffered c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hneg : eval c x y < 0) :
    c 1 1 < 0 ∨ c 2 1 < 0 ∨ c 1 2 < 0 ∨ c 3 1 < 0 ∨ c 2 2 < 0
      ∨ c 1 3 < 0 ∨ c 4 1 < 0 ∨ c 3 2 < 0 ∨ c 2 3 < 0
      ∨ c 1 4 < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h11, h21, h12, h31, h22, h13, h41, h32, h23, h14⟩ :=
    hcon
  exact absurd
    (interior_nonneg_pos c h h11 h21 h12 h31 h22 h13 h41 h32 h23
      h14 hx hy)
    (not_lt.mpr hneg.le)

/-- Coefficient relations forced by five distinct roots of a
sextic: writing `b = a₅ + a₆ * ∑ rᵢ`, one has
`a₀ = -(∏ rᵢ) * b` and `a₁ = e₄ * b - (∏ rᵢ) * a₆`, where `e₄`
is the fourth elementary symmetric function of the roots.  The
proof subtracts `(∏ (X - rᵢ)) * (a₆ X + b)`, chosen to cancel the
degree-6 and degree-5 coefficients, leaving a polynomial of
degree at most four with five distinct roots. -/
theorem sextic_five_roots_coeffs {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    {r : Fin 5 → ℝ} (hrinj : Function.Injective r)
    (hroot : ∀ i, a0 + a1 * r i + a2 * r i ^ 2 + a3 * r i ^ 3
      + a4 * r i ^ 4 + a5 * r i ^ 5 + a6 * r i ^ 6 = 0) :
    a0 = - (∏ i, r i) * (a5 + a6 * ∑ i, r i)
      ∧ a1 = (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4
          + r 0 * r 1 * r 3 * r 4 + r 0 * r 2 * r 3 * r 4
          + r 1 * r 2 * r 3 * r 4) * (a5 + a6 * ∑ i, r i)
        - (∏ i, r i) * a6 := by
  let p : ℝ[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3
    + C a4 * X ^ 4 + C a5 * X ^ 5 + C a6 * X ^ 6
  let q : ℝ[X] := (∏ i, (X - C (r i)))
    * (C a6 * X + C (a5 + a6 * ∑ i, r i))
  have heval : ∀ i, (p - q).eval (r i) = 0 := by
    intro i
    have hq : q.eval (r i) = 0 := by
      simp only [q, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · simp
    have hp : p.eval (r i) = 0 := by
      simp only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      linear_combination hroot i
    simp [hp, hq]
  have hmonic : (∏ i, (X - C (r i)) : ℝ[X]).Monic :=
    monic_prod_X_sub_C r Finset.univ
  have hdeg5 : (∏ i, (X - C (r i)) : ℝ[X]).natDegree = 5 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hc5 : (∏ i, (X - C (r i)) : ℝ[X]).coeff 5 = 1 := by
    have h := hmonic.coeff_natDegree
    rw [hdeg5] at h; exact h
  have hc4 : (∏ i, (X - C (r i)) : ℝ[X]).coeff 4
      = - ∑ i, r i := by
    have h := prod_X_sub_C_coeff_card_pred (s := Finset.univ)
      (f := r) (by simp)
    simpa using h
  have hcgt : ∀ n, 5 < n →
      (∏ i, (X - C (r i)) : ℝ[X]).coeff n = 0 := by
    intro n hn
    exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg5]; exact hn)
  have hq5 : q.coeff 5 = a5 := by
    simp only [q]
    rw [coeff_mul]
    norm_num [Finset.antidiagonal, hc4, hc5, coeff_X]; ring
  have hq6 : q.coeff 6 = a6 := by
    simp only [q]
    rw [coeff_mul]
    norm_num [Finset.antidiagonal, hc4, hc5, coeff_X,
      hcgt 6 (by norm_num)]
  have hqgt : ∀ n, 6 < n → q.coeff n = 0 := by
    intro n hn
    apply coeff_eq_zero_of_natDegree_lt
    calc q.natDegree
        ≤ (∏ i, (X - C (r i)) : ℝ[X]).natDegree
          + (C a6 * X + C (a5 + a6 * ∑ i, r i)).natDegree :=
          natDegree_mul_le
      _ ≤ 5 + 1 := by
          gcongr
          · exact le_of_eq hdeg5
          · compute_degree!
      _ < n := hn
  have hpcoeff : ∀ n, 4 < n → p.coeff n = q.coeff n := by
    intro n hn
    by_cases h5 : n = 5
    · subst h5
      simp only [p]
      norm_num [coeff_add, coeff_mul, Finset.antidiagonal, coeff_C,
        coeff_X, hq5]
    by_cases h6 : n = 6
    · subst h6
      simp only [p]
      norm_num [coeff_add, coeff_mul, Finset.antidiagonal, coeff_C,
        coeff_X, hq6]
    · have h1 : p.coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        calc p.natDegree ≤ 6 := by
              simp only [p]; compute_degree!
          _ < n := by omega
      rw [h1, hqgt n (by omega)]
  have hdeg : (p - q).natDegree < 5 := by
    have hle : (p - q).natDegree ≤ 4 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_sub, hpcoeff n hn, sub_self]
    omega
  have hD : p - q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (p - q) hrinj heval (by simpa using hdeg)
  constructor
  · have h0 := congrArg (fun f : ℝ[X] => f.eval 0) hD
    have hp0 : p.eval 0 = a0 := by simp [p]
    have hq0 : q.eval 0
        = - (∏ i, r i) * (a5 + a6 * ∑ i, r i) := by
      simp only [q, eval_mul, eval_prod, eval_sub, eval_X, eval_C,
        eval_add]
      rw [Finset.prod_congr rfl
        (fun i _ => by ring :
          ∀ i ∈ Finset.univ, (0 : ℝ) - r i = - r i)]
      simp [Finset.prod_neg]
      ring
    simp only [eval_sub, eval_zero, sub_eq_zero] at h0
    rw [hp0, hq0] at h0
    exact h0
  · have h1 := congrArg (fun f : ℝ[X] => f.coeff 1) hD
    have hp1 : p.coeff 1 = a1 := by
      simp only [p]
      norm_num [coeff_add, coeff_mul, Finset.antidiagonal, coeff_C,
        coeff_X]
    have hq1 : q.coeff 1
        = (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4
            + r 0 * r 1 * r 3 * r 4 + r 0 * r 2 * r 3 * r 4
            + r 1 * r 2 * r 3 * r 4) * (a5 + a6 * ∑ i, r i)
          - (∏ i, r i) * a6 := by
      simp only [q]
      rw [coeff_mul]
      norm_num [Finset.antidiagonal]
      rw [Fin.prod_univ_five]
      simp [coeff_mul, Finset.antidiagonal]
      ring_nf
      simp [Fin.sum_univ_five, Fin.prod_univ_five]
      ring
    simp only [coeff_sub, coeff_zero, sub_eq_zero] at h1
    rw [hp1, hq1] at h1
    exact h1

/-- A sextic with `a₀, a₅, a₆ > 0` has no five distinct positive
roots: five positive roots would force
`a₀ = -(∏ rᵢ)(a₅ + a₆ ∑ rᵢ) < 0`. -/
theorem sextic_no_five_pos_roots_a5 {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (ha0 : 0 < a0) (ha5 : 0 < a5) (ha6 : 0 < a6)
    {r : Fin 5 → ℝ} (hrpos : ∀ i, 0 < r i)
    (hrinj : Function.Injective r)
    (hroot : ∀ i, a0 + a1 * r i + a2 * r i ^ 2 + a3 * r i ^ 3
      + a4 * r i ^ 4 + a5 * r i ^ 5 + a6 * r i ^ 6 = 0) : False := by
  obtain ⟨h0, -⟩ := sextic_five_roots_coeffs hrinj hroot
  have hprod : 0 < ∏ i, r i :=
    Finset.prod_pos (fun i _ => hrpos i)
  have hsum : 0 < ∑ i, r i :=
    Finset.sum_pos (fun i _ => hrpos i) ⟨0, Finset.mem_univ 0⟩
  have : a0 < 0 := by
    rw [h0]
    have : 0 < (∏ i, r i) * (a5 + a6 * ∑ i, r i) := by positivity
    linarith
  linarith

/-- A sextic with `a₀, a₁, a₆ > 0` also has no five distinct
positive roots: five positive roots force `b = a₅ + a₆ ∑ rᵢ < 0`
from `a₀ = -(∏ rᵢ) b > 0`, and then
`a₁ = e₄ b - (∏ rᵢ) a₆ < 0`. -/
theorem sextic_no_five_pos_roots_a1 {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha6 : 0 < a6)
    {r : Fin 5 → ℝ} (hrpos : ∀ i, 0 < r i)
    (hrinj : Function.Injective r)
    (hroot : ∀ i, a0 + a1 * r i + a2 * r i ^ 2 + a3 * r i ^ 3
      + a4 * r i ^ 4 + a5 * r i ^ 5 + a6 * r i ^ 6 = 0) : False := by
  obtain ⟨h0, h1⟩ := sextic_five_roots_coeffs hrinj hroot
  have hprod : 0 < ∏ i, r i :=
    Finset.prod_pos (fun i _ => hrpos i)
  have hb : a5 + a6 * ∑ i, r i < 0 := by
    by_contra hb
    push Not at hb
    have : a0 ≤ 0 := by
      rw [h0]
      have hnn : 0 ≤ (∏ i, r i) * (a5 + a6 * ∑ i, r i) :=
        mul_nonneg hprod.le hb
      linarith
    linarith
  have he4 : 0 < r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4
      + r 0 * r 1 * r 3 * r 4 + r 0 * r 2 * r 3 * r 4
      + r 1 * r 2 * r 3 * r 4 := by
    have h0' := hrpos 0
    have h1' := hrpos 1
    have h2' := hrpos 2
    have h3' := hrpos 3
    have h4' := hrpos 4
    positivity
  have : a1 < 0 := by
    rw [h1]
    have hneg : (r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4
        + r 0 * r 1 * r 3 * r 4 + r 0 * r 2 * r 3 * r 4
        + r 1 * r 2 * r 3 * r 4) * (a5 + a6 * ∑ i, r i) < 0 :=
      mul_neg_of_pos_of_neg he4 hb
    have hpos : 0 < (∏ i, r i) * a6 := mul_pos hprod ha6
    linarith
  linarith

/-- No ray from the origin meets a buffered sextic in five
distinct positive-quadrant points: along a ray the constant,
linear and degree-6 coefficients are all positive. -/
theorem ray_no_five_points (c : ℕ → ℕ → ℝ) (h : Buffered c)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {s : Fin 5 → ℝ}
    (hspos : ∀ i, 0 < s i) (hsinj : Function.Injective s)
    (hroot : ∀ i, eval c (s i * x) (s i * y) = 0) : False := by
  have hlead := leading_pos c h hx hy
  obtain ⟨h00, h10, h01, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -⟩ := h
  apply sextic_no_five_pos_roots_a1 (a0 := c 0 0)
    (a1 := c 1 0 * x + c 0 1 * y)
    (a2 := c 2 0 * x ^ 2 + c 1 1 * x * y + c 0 2 * y ^ 2)
    (a3 := c 3 0 * x ^ 3 + c 2 1 * x ^ 2 * y + c 1 2 * x * y ^ 2
      + c 0 3 * y ^ 3)
    (a4 := c 4 0 * x ^ 4 + c 3 1 * x ^ 3 * y
      + c 2 2 * x ^ 2 * y ^ 2 + c 1 3 * x * y ^ 3 + c 0 4 * y ^ 4)
    (a5 := c 5 0 * x ^ 5 + c 4 1 * x ^ 4 * y
      + c 3 2 * x ^ 3 * y ^ 2 + c 2 3 * x ^ 2 * y ^ 3
      + c 1 4 * x * y ^ 4 + c 0 5 * y ^ 5)
    (a6 := c 6 0 * x ^ 6 + c 5 1 * x ^ 5 * y
      + c 4 2 * x ^ 4 * y ^ 2 + c 3 3 * x ^ 3 * y ^ 3
      + c 2 4 * x ^ 2 * y ^ 4 + c 1 5 * x * y ^ 5
      + c 0 6 * y ^ 6) h00 (by positivity)
    hlead hspos hsinj
  intro i
  have hi := hroot i
  unfold eval at hi
  linear_combination hi

/-- No vertical line `x = x₀ > 0` meets a buffered sextic in five
distinct positive-quadrant points: as a polynomial in `y` the
constant coefficient is the (positive) axis value, and the
degree-5 and degree-6 coefficients are positive. -/
theorem vertical_no_five_points (c : ℕ → ℕ → ℝ) (h : Buffered c)
    {x : ℝ} (hx : 0 < x) {s : Fin 5 → ℝ}
    (hspos : ∀ i, 0 < s i) (hsinj : Function.Injective s)
    (hroot : ∀ i, eval c x (s i) = 0) : False := by
  obtain ⟨h00, h10, h01, h20, h02, h30, h03, h40, h04, h50,
    h05, h60, h51, h42, h33, h24, h15, h06⟩ := h
  apply sextic_no_five_pos_roots_a5
    (a0 := c 0 0 + c 1 0 * x + c 2 0 * x ^ 2 + c 3 0 * x ^ 3
      + c 4 0 * x ^ 4 + c 5 0 * x ^ 5 + c 6 0 * x ^ 6)
    (a1 := c 0 1 + c 1 1 * x + c 2 1 * x ^ 2 + c 3 1 * x ^ 3
      + c 4 1 * x ^ 4 + c 5 1 * x ^ 5)
    (a2 := c 0 2 + c 1 2 * x + c 2 2 * x ^ 2 + c 3 2 * x ^ 3
      + c 4 2 * x ^ 4)
    (a3 := c 0 3 + c 1 3 * x + c 2 3 * x ^ 2 + c 3 3 * x ^ 3)
    (a4 := c 0 4 + c 1 4 * x + c 2 4 * x ^ 2)
    (a5 := c 0 5 + c 1 5 * x) (a6 := c 0 6)
    (by positivity) (by positivity) h06 hspos hsinj
  intro i
  have hi := hroot i
  unfold eval at hi
  linear_combination hi

/-- No horizontal line `y = y₀ > 0` meets a buffered sextic in
five distinct positive-quadrant points. -/
theorem horizontal_no_five_points (c : ℕ → ℕ → ℝ) (h : Buffered c)
    {y : ℝ} (hy : 0 < y) {s : Fin 5 → ℝ}
    (hspos : ∀ i, 0 < s i) (hsinj : Function.Injective s)
    (hroot : ∀ i, eval c (s i) y = 0) : False := by
  obtain ⟨h00, h10, h01, h20, h02, h30, h03, h40, h04, h50,
    h05, h60, h51, h42, h33, h24, h15, h06⟩ := h
  apply sextic_no_five_pos_roots_a5
    (a0 := c 0 0 + c 0 1 * y + c 0 2 * y ^ 2 + c 0 3 * y ^ 3
      + c 0 4 * y ^ 4 + c 0 5 * y ^ 5 + c 0 6 * y ^ 6)
    (a1 := c 1 0 + c 1 1 * y + c 1 2 * y ^ 2 + c 1 3 * y ^ 3
      + c 1 4 * y ^ 4 + c 1 5 * y ^ 5)
    (a2 := c 2 0 + c 2 1 * y + c 2 2 * y ^ 2 + c 2 3 * y ^ 3
      + c 2 4 * y ^ 4)
    (a3 := c 3 0 + c 3 1 * y + c 3 2 * y ^ 2 + c 3 3 * y ^ 3)
    (a4 := c 4 0 + c 4 1 * y + c 4 2 * y ^ 2)
    (a5 := c 5 0 + c 5 1 * y) (a6 := c 6 0)
    (by positivity) (by positivity) h60 hspos hsinj
  intro i
  have hi := hroot i
  unfold eval at hi
  linear_combination hi

/-- An explicit buffered sextic found by linear programming
(maximising the margin at four target wells subject to grid
barrier constraints, then rounding coefficients to tenths; all
boundary coefficients not listed are `1/1000`).  On a log grid it
has four negative components in the positive quadrant, around
`(3/5, 3/5)`, `(3/5, 17/10)`, `(17/10, 3/5)` and
`(17/10, 17/10)`.  This is a search shadow, not an oval count
proof, and far from eleven ovals. -/
noncomputable def fourWell (x y : ℝ) : ℝ :=
  10 + (23 / 10) * x + (23 / 10) * y
    + (17 / 10) * x ^ 2 - (1609 / 10) * x * y + (17 / 10) * y ^ 2
    + (1 / 1000) * x ^ 3 + (1567 / 10) * x ^ 2 * y
    + (1567 / 10) * x * y ^ 2 + (1 / 1000) * y ^ 3
    + (1 / 1000) * x ^ 4 - (399 / 5) * x ^ 3 * y
    - (284 / 5) * x ^ 2 * y ^ 2 - (399 / 5) * x * y ^ 3
    + (1 / 1000) * y ^ 4
    + (1 / 1000) * x ^ 5 + (139 / 10) * x ^ 4 * y
    + (109 / 10) * x ^ 3 * y ^ 2 + (109 / 10) * x ^ 2 * y ^ 3
    + (139 / 10) * x * y ^ 4 + (1 / 1000) * y ^ 5
    + (1 / 1000) * x ^ 6 + (1 / 1000) * x ^ 5 * y
    + (1 / 1000) * x ^ 4 * y ^ 2 + (1 / 1000) * x ^ 3 * y ^ 3
    + (1 / 1000) * x ^ 2 * y ^ 4 + (1 / 1000) * x * y ^ 5
    + (1 / 1000) * y ^ 6

theorem fourWell_centres_neg :
    fourWell (3 / 5) (3 / 5) < 0 ∧ fourWell (3 / 5) (17 / 10) < 0
      ∧ fourWell (17 / 10) (3 / 5) < 0
      ∧ fourWell (17 / 10) (17 / 10) < 0 := by
  unfold fourWell
  norm_num

theorem fourWell_separators_pos :
    0 < fourWell 1 1 ∧ 0 < fourWell 1 (3 / 5)
      ∧ 0 < fourWell 1 (17 / 10) ∧ 0 < fourWell (3 / 5) 1
      ∧ 0 < fourWell (17 / 10) 1 := by
  unfold fourWell
  norm_num

/-- Coefficient count: 28 monomials of degree at most six, of
which 18 are on the Newton-triangle boundary and 10 interior. -/
theorem coefficient_count : (28 : ℕ) = 18 + 10 := by norm_num

/-- Scale arithmetic for the search: four wells found, eleven
ovals wanted, Harnack maximum eleven in degree six. -/
theorem scale_window :
    (4 : ℕ) < 11 ∧ M 6 = 11 ∧ (28 : ℕ) = 18 + 10 := by
  norm_num [M]

theorem main_subcase :
    M 6 = 11 ∧ fourWell (3 / 5) (3 / 5) < 0
      ∧ fourWell (17 / 10) (17 / 10) < 0 ∧ 0 < fourWell 1 1 := by
  exact ⟨M_values.2.2.2.1, fourWell_centres_neg.1,
    fourWell_centres_neg.2.2.2, fourWell_separators_pos.1⟩

#print axioms M_values
#print axioms eval_axis_x_pos
#print axioms eval_axis_y_pos
#print axioms leading_pos
#print axioms interior_nonneg_pos
#print axioms interior_negative_necessary
#print axioms sextic_five_roots_coeffs
#print axioms sextic_no_five_pos_roots_a5
#print axioms sextic_no_five_pos_roots_a1
#print axioms ray_no_five_points
#print axioms vertical_no_five_points
#print axioms horizontal_no_five_points
#print axioms fourWell_centres_neg
#print axioms fourWell_separators_pos
#print axioms coefficient_count
#print axioms scale_window
#print axioms main_subcase

end ChemicalSexticSubcases
