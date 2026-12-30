import Mathlib.Tactic

/-!
Non-progress subcases for `pam-1d-reachability`, under own explicit
definitions. Reachability for general one-dimensional piecewise
affine maps is untouched; no decidability result is proved here.
-/

namespace PamSubcases

/-- A single affine piece `x ↦ a * x + b`. -/
def aff (a b x : ℝ) : ℝ := a * x + b

/-- A two-interval piecewise affine map, split at `c`. -/
noncomputable def pam (a₁ b₁ a₂ b₂ c x : ℝ) : ℝ :=
  if x < c then aff a₁ b₁ x else aff a₂ b₂ x

theorem pam_of_lt {a₁ b₁ a₂ b₂ c x : ℝ} (h : x < c) :
    pam a₁ b₁ a₂ b₂ c x = a₁ * x + b₁ := by
  simp [pam, aff, h]

theorem pam_of_ge {a₁ b₁ a₂ b₂ c x : ℝ} (h : c ≤ x) :
    pam a₁ b₁ a₂ b₂ c x = a₂ * x + b₂ := by
  simp [pam, aff, not_lt.mpr h]

/-- Composition of affine pieces is affine, slopes multiply. -/
theorem aff_comp (a b a' b' x : ℝ) :
    aff a' b' (aff a b x) = aff (a' * a) (a' * b + b') x := by
  simp [aff]; ring

/-- Iterating an affine piece, centred at its fixed point. -/
theorem aff_iterate_sub_fixed {a b : ℝ} (ha : a ≠ 1) (n : ℕ) (x : ℝ) :
    (aff a b)^[n] x - b / (1 - a) = a ^ n * (x - b / (1 - a)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have step : aff a b ((aff a b)^[k] x) - b / (1 - a)
        = a * ((aff a b)^[k] x - b / (1 - a)) := by
      simp [aff]; field_simp; ring
    rw [step, ih, pow_succ]; ring

/-- Distance to the fixed point scales by `|a| ^ n`. -/
theorem aff_iterate_dist {a b : ℝ} (ha : a ≠ 1) (n : ℕ) (x : ℝ) :
    |(aff a b)^[n] x - b / (1 - a)| = |a| ^ n * |x - b / (1 - a)| := by
  rw [aff_iterate_sub_fixed ha, abs_mul, abs_pow]

/-- A contracting affine piece has a unique fixed point. -/
theorem aff_fixed_unique {a b x y : ℝ} (ha : a ≠ 1)
    (hx : aff a b x = x) (hy : aff a b y = y) : x = y := by
  simp [aff] at hx hy
  have h : (1 - a) * x = (1 - a) * y := by linarith
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ha)) h

theorem aff_fixed_point {a b : ℝ} (ha : a ≠ 1) :
    aff a b (b / (1 - a)) = b / (1 - a) := by
  simp [aff]
  field_simp
  ring

/-- Translation pieces iterate by adding `n * b`. -/
theorem aff_one_iterate (b : ℝ) (n : ℕ) (x : ℝ) :
    (aff 1 b)^[n] x = x + n * b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [aff]
    ring

/-- A translation with nonzero step reaches each point at most once. -/
theorem aff_one_reach_unique {b x y : ℝ} (hb : b ≠ 0) {m n : ℕ}
    (hm : (aff 1 b)^[m] x = y) (hn : (aff 1 b)^[n] x = y) : m = n := by
  rw [aff_one_iterate] at hm hn
  have h : (m : ℝ) * b = n * b := by linarith
  have := mul_right_cancel₀ hb h
  exact_mod_cast this

/-- Slope `-1` pieces are involutions: period at most two. -/
theorem aff_neg_one_iterate_two (b x : ℝ) :
    (aff (-1) b)^[2] x = x := by
  simp [aff, Function.iterate_succ_apply']

/-- Slope `0` pieces are constant after one step. -/
theorem aff_zero_iterate {b : ℝ} {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (aff 0 b)^[n] x = b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Function.iterate_succ_apply']
  simp [aff]

/-- Nonzero-slope affine pieces are injective. -/
theorem aff_injective {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Function.Injective (aff a b) := by
  intro x y h
  simp [aff] at h
  rcases h with h | h
  · exact h
  · exact absurd h ha

/-- A Lipschitz map contracts distances under iteration. -/
theorem lipschitz_iterate_le {f : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) (n : ℕ) (x y : ℝ) :
    |f^[n] x - f^[n] y| ≤ q ^ n * |x - y| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc |f (f^[k] x) - f (f^[k] y)| ≤ q * |f^[k] x - f^[k] y| := hf _ _
      _ ≤ q * (q ^ k * |x - y|) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * |x - y| := by ring

/-- A periodic point of a strict contraction is a fixed point. -/
theorem periodic_eq_fixed_of_contraction {f : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|)
    {x : ℝ} {n : ℕ} (hn : 0 < n) (hper : f^[n] x = x) :
    f x = x := by
  have e1 : f^[n] (f x) = f x := by
    rw [← Function.iterate_succ_apply f n x,
      Function.iterate_succ_apply' f n x, hper]
  have h1 : |f x - x| = |f^[n] (f x) - f^[n] x| := by
    rw [e1, hper]
  have h2 := lipschitz_iterate_le hq0 hf n (f x) x
  rw [← h1] at h2
  have hqpow : q ^ n < 1 := pow_lt_one₀ hq0 hq1 (Nat.pos_iff_ne_zero.mp hn)
  by_contra hne
  have hpos : 0 < |f x - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_lt_mul_of_pos_right hqpow hpos]

/-- Integer affine pieces preserve the integers. -/
theorem aff_int_preserves (a b x : ℤ) : ∃ y : ℤ, aff a b x = y := by
  exact ⟨a * x + b, by simp [aff]⟩

/-- Doubling from `1` never reaches an odd integer above `1`:
every positive iterate is even. -/
theorem doubling_even {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, (aff 2 0)^[n] (1 : ℝ) = 2 * k := by
  have hval : ∀ m : ℕ, (aff 2 0)^[m] (1 : ℝ) = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [aff, pow_succ]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  refine ⟨2 ^ m, ?_⟩
  rw [hval]
  push_cast
  rw [pow_succ]
  ring

/-- Slope products along an orbit: if every piece slope is at most
`q` in absolute value, an `n`-step slope product is at most `q ^ n`. -/
theorem slope_product_le {q : ℝ} (hq : 0 ≤ q) {ι : Type*}
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ q) (s : List ι) :
    |(s.map a).prod| ≤ q ^ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp [List.map_cons, List.prod_cons, abs_mul, pow_succ]
    calc |a i| * |(s.map a).prod| ≤ q * q ^ s.length :=
          mul_le_mul (ha i) ih (abs_nonneg _) hq
      _ = q ^ s.length * q := by ring

theorem scale_window : (1 : ℝ) / 2 < 1 ∧ (2 : ℕ) ^ 10 = 1024 := by
  norm_num

theorem main_subcase :
    (∀ a b x : ℝ, aff a b x = a * x + b) ∧
    (∀ b x : ℝ, (aff (-1) b)^[2] x = x) ∧
    (∀ b : ℝ, ∀ n : ℕ, ∀ x : ℝ, (aff 1 b)^[n] x = x + n * b) :=
  ⟨fun _ _ _ => rfl, aff_neg_one_iterate_two, aff_one_iterate⟩

#print axioms pam_of_lt
#print axioms pam_of_ge
#print axioms aff_comp
#print axioms aff_iterate_sub_fixed
#print axioms aff_iterate_dist
#print axioms aff_fixed_unique
#print axioms aff_fixed_point
#print axioms aff_one_iterate
#print axioms aff_one_reach_unique
#print axioms aff_neg_one_iterate_two
#print axioms aff_zero_iterate
#print axioms aff_injective
#print axioms lipschitz_iterate_le
#print axioms periodic_eq_fixed_of_contraction
#print axioms aff_int_preserves
#print axioms doubling_even
#print axioms slope_product_le
#print axioms scale_window
#print axioms main_subcase

end PamSubcases
