import Mathlib.Tactic

/-!
Non-progress subcases for
`irrational-lattices-same-powder-peak-positions`
(Left to Solve chemistry iteration 31, entry 621; general
catalogue).

Posed target (catalogue title): which non-rational lattices
can give the same powder peak positions?  No exact statement
was extracted (desk outage; chosen from stored catalogue
ID/title metadata, `known` fields not printed).  Own explicit
definitions below: a planar lattice through its Gram entries
`a, b, c`, with squared powder peak positions
`Q a b c m n = a m² + 2 b m n + c n²` for integer `m, n`.
This does **not** claim the posed problem, which is untouched:
no classification of non-rational lattices with a given powder
spectrum is proved or refuted.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace PowderPeakSubcases

/-- Squared length (powder peak position, up to the usual
reciprocal-lattice convention) of the lattice vector with
integer coordinates `m, n` for Gram entries `a, b, c`. -/
def Q (a b c : ℝ) (m n : ℤ) : ℝ :=
  a * (m : ℝ) ^ 2 + 2 * b * (m : ℝ) * (n : ℝ) + c * (n : ℝ) ^ 2

theorem Q_zero (a b c : ℝ) : Q a b c 0 0 = 0 := by
  simp [Q]

theorem Q_neg (a b c : ℝ) (m n : ℤ) :
    Q a b c (-m) (-n) = Q a b c m n := by
  simp only [Q, Int.cast_neg]
  ring

/-- Every nonzero peak comes with its antipode: peak
multiplicities from lattice vectors are paired. -/
theorem Q_antipode {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (-m, -n) ≠ (m, n) := by
  intro hEq
  simp only [Prod.mk.injEq] at hEq
  rcases h with hm | hn
  · exact hm (by omega)
  · exact hn (by omega)

theorem Q_swap (a b c : ℝ) (m n : ℤ) :
    Q c b a n m = Q a b c m n := by
  simp only [Q]
  ring

theorem Q_sign_b (a b c : ℝ) (m n : ℤ) :
    Q a (-b) c m (-n) = Q a b c m n := by
  simp only [Q, Int.cast_neg]
  ring

/-- Scaling the Gram matrix scales every peak position by the
same factor, so peak ratios are scale invariant. -/
theorem Q_scale (t a b c : ℝ) (m n : ℤ) :
    Q (t * a) (t * b) (t * c) m n = t * Q a b c m n := by
  simp only [Q]
  ring

theorem Q_ratio_scale {t a b c : ℝ} (ht : t ≠ 0)
    {m n m' n' : ℤ} (h : Q a b c m' n' ≠ 0) :
    Q (t * a) (t * b) (t * c) m n /
        Q (t * a) (t * b) (t * c) m' n' =
      Q a b c m n / Q a b c m' n' := by
  rw [Q_scale, Q_scale]
  field_simp

/-- Completing the square: `a * Q` is a sum of two squares
when `b² ≤ a * c`. -/
theorem a_mul_Q (a b c : ℝ) (m n : ℤ) :
    a * Q a b c m n =
      (a * (m : ℝ) + b * (n : ℝ)) ^ 2 + (a * c - b ^ 2) * (n : ℝ) ^ 2 := by
  simp only [Q]
  ring

theorem Q_nonneg {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c)
    (m n : ℤ) : 0 ≤ Q a b c m n := by
  have h := a_mul_Q a b c m n
  have h1 : 0 ≤ a * Q a b c m n := by
    rw [h]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith) (sq_nonneg _))
  have h1' : 0 ≤ Q a b c m n * a := by rwa [mul_comm] at h1
  exact nonneg_of_mul_nonneg_left h1' ha

theorem Q_pos {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c)
    {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) : 0 < Q a b c m n := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    rcases h with hm | hn'
    · simp only [Q, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact mul_pos ha (by positivity)
    · exact absurd rfl hn'
  · have h1 : 0 < a * Q a b c m n := by
      rw [a_mul_Q]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (by linarith) (by positivity))
    have h1' : 0 < Q a b c m n * a := by rwa [mul_comm] at h1
    exact pos_of_mul_pos_left h1' (le_of_lt ha)

/-- Shear basis change: the Gram matrix of `(e₁, e₁ + e₂)`
reparametrises the same peak set. -/
theorem Q_shear (a b c : ℝ) (m n : ℤ) :
    Q a (a + b) (a + 2 * b + c) m n = Q a b c (m + n) n := by
  simp only [Q, Int.cast_add]
  ring

/-- The three basis peaks recover the Gram entries. -/
theorem gram_recovered (a b c : ℝ) :
    Q a b c 1 0 = a ∧ Q a b c 0 1 = c ∧
      (Q a b c 1 1 - Q a b c 1 0 - Q a b c 0 1) / 2 = b := by
  refine ⟨by simp [Q], by simp [Q], ?_⟩
  simp only [Q]
  norm_num
  ring

/-- Rational Gram entries with a common denominator put every
peak in `(1/d) ℤ`. -/
theorem Q_rational_denominator (A B C d : ℤ) (hd : d ≠ 0)
    (m n : ℤ) :
    Q (A / d : ℝ) (B / d : ℝ) (C / d : ℝ) m n =
      ((A * m ^ 2 + 2 * B * m * n + C * n ^ 2 : ℤ) : ℝ) / d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [Q]
  push_cast
  field_simp

/-- Gram entries that are all multiples of one real `t` give
peaks that are all multiples of `t`: a scaled rational form
has rational peak ratios. -/
theorem Q_common_factor (t : ℝ) (A B C m n : ℤ) :
    Q (t * A) (t * B) (t * C) m n =
      t * ((A * m ^ 2 + 2 * B * m * n + C * n ^ 2 : ℤ) : ℝ) := by
  simp only [Q]
  push_cast
  ring

/-- The irrational rectangular lattice with Gram entries
`√2, 0, 1/√2` has peaks `(2m² + n²)/√2`: irrational peak
positions with rational (indeed integral) ratios. -/
theorem Q_rect_sqrt_two (m n : ℤ) :
    Q (Real.sqrt 2) 0 (1 / Real.sqrt 2) m n =
      ((2 * m ^ 2 + n ^ 2 : ℤ) : ℝ) / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Q]
  push_cast
  field_simp
  nlinarith [h2]

theorem rect_sqrt_two_ratio :
    Real.sqrt 2 / (1 / Real.sqrt 2) = 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h2]

theorem rect_sqrt_two_det :
    Real.sqrt 2 * (1 / Real.sqrt 2) - (0 : ℝ) ^ 2 = 1 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_one_div_cancel hs]
  norm_num

/-- Square lattice peaks are sums of two squares. -/
theorem Q_square (m n : ℤ) :
    Q 1 0 1 m n = ((m ^ 2 + n ^ 2 : ℤ) : ℝ) := by
  simp only [Q]
  push_cast
  ring

theorem square_first_peaks :
    Q 1 0 1 1 0 = 1 ∧ Q 1 0 1 1 1 = 2 ∧ Q 1 0 1 2 0 = 4 ∧
      Q 1 0 1 2 1 = 5 := by
  refine ⟨by simp [Q], by norm_num [Q], by norm_num [Q],
    by norm_num [Q]⟩

/-- Hexagonal lattice: six unit peaks, then peaks at `3`. -/
theorem hexagonal_peaks :
    Q 1 (-1 / 2) 1 1 0 = 1 ∧ Q 1 (-1 / 2) 1 0 1 = 1 ∧
      Q 1 (-1 / 2) 1 1 1 = 1 ∧ Q 1 (-1 / 2) 1 1 (-1) = 3 ∧
      Q 1 (-1 / 2) 1 2 0 = 4 := by
  norm_num [Q]

theorem hexagonal_det : (1 : ℝ) * 1 - (-1 / 2) ^ 2 = 3 / 4 := by
  norm_num

/-- Integer shadow for a reduced form: `m² - |mn| + n² ≥ 1`
away from the origin. -/
theorem reduced_integer_shadow {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ m ^ 2 - |m * n| + n ^ 2 := by
  have h1 : 2 * |m * n| ≤ m ^ 2 + n ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|m| - |n|), sq_abs m, sq_abs n,
      abs_nonneg m, abs_nonneg n, mul_nonneg (abs_nonneg m) (abs_nonneg n)]
  rcases h with hm | hn
  · have hm2 : 1 ≤ m ^ 2 := by
      have : 1 ≤ |m| := Int.one_le_abs hm
      nlinarith [sq_abs m]
    nlinarith [sq_nonneg (m - n), sq_nonneg (m + n),
      abs_nonneg (m * n), h1, hm2, sq_nonneg n]
  · have hn2 : 1 ≤ n ^ 2 := by
      have : 1 ≤ |n| := Int.one_le_abs hn
      nlinarith [sq_abs n]
    nlinarith [sq_nonneg (m - n), sq_nonneg (m + n),
      abs_nonneg (m * n), h1, hn2, sq_nonneg m]

/-- Reduced-form minimum shadow: if `0 < a ≤ c` and
`2|b| ≤ a`, every nonzero peak is at least `a`, so `a` is the
first powder peak position. -/
theorem Q_reduced_min {a b c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hb : 2 * |b| ≤ a) {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    a ≤ Q a b c m n := by
  have hshadow := reduced_integer_shadow h
  have hshadowR : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ) * (n : ℝ)| +
      (n : ℝ) ^ 2 := by
    have := hshadow
    have hcast : ((m ^ 2 - |m * n| + n ^ 2 : ℤ) : ℝ) =
        (m : ℝ) ^ 2 - |(m : ℝ) * (n : ℝ)| + (n : ℝ) ^ 2 := by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_pow,
        Int.cast_abs, Int.cast_mul]
    rw [← hcast]
    exact_mod_cast this
  have hcross : -(a * |(m : ℝ) * (n : ℝ)|) ≤
      2 * b * (m : ℝ) * (n : ℝ) := by
    have h1 : |2 * b * (m : ℝ) * (n : ℝ)| ≤
        a * |(m : ℝ) * (n : ℝ)| := by
      rw [abs_mul, abs_mul]
      have hb' : |2 * b| ≤ a := by
        rw [abs_mul]
        simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith [hb]
      calc |2 * b| * |(m : ℝ)| * |(n : ℝ)|
          = |2 * b| * |(m : ℝ) * (n : ℝ)| := by simp only [abs_mul]; ring
        _ ≤ a * |(m : ℝ) * (n : ℝ)| :=
            mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
    exact neg_le_of_abs_le h1
  have hn2 : a * (n : ℝ) ^ 2 ≤ c * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hac (sq_nonneg _)
  simp only [Q]
  nlinarith [hshadowR, hcross, hn2, ha]

theorem det_scale (t a b c : ℝ) :
    (t * a) * (t * c) - (t * b) ^ 2 = t ^ 2 * (a * c - b ^ 2) := by
  ring

/-- Search-value ordering from `powder31_search.py`: first
distinct peaks square `1,2,4`, hexagonal `1,3`, rectangular
`√2`-lattice ratios `1,2,3,4,6`. -/
theorem search_ordering :
    (1 : ℝ) < 2 ∧ (2 : ℝ) < 4 ∧ (1 : ℝ) < 3 ∧
      (3 : ℝ) / 4 < 1 ∧ (1 : ℝ) < 6 := by
  norm_num

theorem scale_window : (591 : ℕ) < 621 ∧ 621 < 1000 := by
  norm_num

theorem main_subcase :
    Q 1 0 1 1 1 = 2 ∧
      (∀ m n : ℤ, Q (Real.sqrt 2) 0 (1 / Real.sqrt 2) m n =
        ((2 * m ^ 2 + n ^ 2 : ℤ) : ℝ) / Real.sqrt 2) ∧
      (∀ a b c : ℝ, Q a (a + b) (a + 2 * b + c) 1 1 =
        Q a b c 2 1) :=
  ⟨square_first_peaks.2.1, Q_rect_sqrt_two,
    fun a b c => Q_shear a b c 1 1⟩

#print axioms Q_zero
#print axioms Q_neg
#print axioms Q_antipode
#print axioms Q_swap
#print axioms Q_sign_b
#print axioms Q_scale
#print axioms Q_ratio_scale
#print axioms a_mul_Q
#print axioms Q_nonneg
#print axioms Q_pos
#print axioms Q_shear
#print axioms gram_recovered
#print axioms Q_rational_denominator
#print axioms Q_common_factor
#print axioms Q_rect_sqrt_two
#print axioms rect_sqrt_two_ratio
#print axioms rect_sqrt_two_det
#print axioms Q_square
#print axioms square_first_peaks
#print axioms hexagonal_peaks
#print axioms hexagonal_det
#print axioms reduced_integer_shadow
#print axioms Q_reduced_min
#print axioms det_scale
#print axioms search_ordering
#print axioms scale_window
#print axioms main_subcase

end PowderPeakSubcases
