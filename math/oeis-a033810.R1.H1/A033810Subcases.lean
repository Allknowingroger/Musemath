import Mathlib.Tactic

/-!
# A033810 subcases (explicitly non-progress)

Target H1 (open here): for all `n ≥ 1000`, the birthday-collision
probability with the explicit asymptotic number of people in the brief
is at least `1 / 2`.

Proved below, independently written, for our own rational
`pDistinct n k = ∏ i < k, (n - i) / n` (probability that `k` people
with `n` equally likely birthdays are all distinct):

* product formula, nonnegativity, `pDistinct n k ≤ 1`;
* antitonicity in `k` and monotonicity in `n`;
* union bound `1 - pDistinct n k ≤ k * (k - 1) / (2 * n)`, hence
  `k * (k - 1) ≤ n` implies `1 / 2 ≤ pDistinct n k`;
* exact thresholds: `(365, 23)`, `(100, 13)` and `(1000, 38)` are
  where `pDistinct` first drops to at most `1 / 2` (exact rational
  computation).

The asymptotic H1 formula for `n ≥ 1000` is untouched; this is
explicitly non-progress.
-/

namespace A033810Subcases

/-- Probability that `k` birthdays among `n` days are all distinct,
defined recursively over the rationals. -/
def pDistinct : ℕ → ℕ → ℚ
  | _, 0 => 1
  | n, k + 1 => pDistinct n k * (((n : ℚ) - k) / n)

theorem pDistinct_zero (n : ℕ) : pDistinct n 0 = 1 := rfl

theorem pDistinct_succ (n k : ℕ) :
    pDistinct n (k + 1) = pDistinct n k * (((n : ℚ) - k) / n) := rfl

theorem pDistinct_eq_prod (n k : ℕ) :
    pDistinct n k = ∏ i ∈ Finset.range k, ((n : ℚ) - i) / n := by
  induction k with
  | zero => simp [pDistinct_zero]
  | succ k ih => rw [pDistinct_succ, ih, Finset.prod_range_succ]

theorem factor_nonneg {n k : ℕ} (h : k ≤ n) :
    0 ≤ ((n : ℚ) - k) / n :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

theorem factor_le_one {n k : ℕ} (hn : 0 < n) :
    ((n : ℚ) - k) / n ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hn)]
  exact sub_le_self _ (by positivity)

theorem pDistinct_nonneg {n k : ℕ} (h : k ≤ n + 1) :
    0 ≤ pDistinct n k := by
  revert h
  induction k with
  | zero => intro _; simp [pDistinct_zero]
  | succ k ih =>
      intro h
      rw [pDistinct_succ]
      exact mul_nonneg (ih (by omega)) (factor_nonneg (by omega))

theorem pDistinct_le_one {n k : ℕ} (hn : 0 < n) (h : k ≤ n + 1) :
    pDistinct n k ≤ 1 := by
  revert h
  induction k with
  | zero => intro _; simp [pDistinct_zero]
  | succ k ih =>
      intro h
      rw [pDistinct_succ]
      calc pDistinct n k * (((n : ℚ) - k) / n)
          ≤ 1 * 1 :=
            mul_le_mul (ih (by omega)) (factor_le_one hn)
              (factor_nonneg (by omega)) zero_le_one
        _ = 1 := one_mul 1

theorem pDistinct_succ_le {n k : ℕ} (hn : 0 < n) (h : k ≤ n) :
    pDistinct n (k + 1) ≤ pDistinct n k := by
  rw [pDistinct_succ]
  calc pDistinct n k * (((n : ℚ) - k) / n)
      ≤ pDistinct n k * 1 :=
        mul_le_mul_of_nonneg_left (factor_le_one hn)
          (pDistinct_nonneg (by omega))
    _ = pDistinct n k := mul_one _

/-- `pDistinct n` is antitone in the number of people. -/
theorem pDistinct_antitone {n k j : ℕ} (hn : 0 < n)
    (hkj : k ≤ j) (hj : j ≤ n + 1) :
    pDistinct n j ≤ pDistinct n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : pDistinct n (k + d + 1) ≤ pDistinct n (k + d) :=
        pDistinct_succ_le hn (by omega)
      have h2 : pDistinct n (k + d) ≤ pDistinct n k :=
        ih (show k ≤ k + d by omega) (show k + d ≤ n + 1 by omega)
      calc pDistinct n (k + (d + 1)) = pDistinct n (k + d + 1) := rfl
        _ ≤ pDistinct n k := le_trans h1 h2

/-- `pDistinct · k` is monotone in the number of days. -/
theorem pDistinct_mono_days {n m k : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (h : k ≤ n + 1) :
    pDistinct n k ≤ pDistinct m k := by
  revert h
  induction k with
  | zero => intro _; simp [pDistinct_zero]
  | succ k ih =>
      intro h
      have hm : 0 < m := lt_of_lt_of_le hn hnm
      have hfactor : ((n : ℚ) - k) / n ≤ ((m : ℚ) - k) / m := by
        rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hm)]
        have hkn : (k : ℚ) * n ≤ k * m :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hnm) (by positivity)
        have : ((n : ℚ) - k) * m = n * m - k * m := by ring
        have : ((m : ℚ) - k) * n = n * m - k * n := by ring
        linarith
      rw [pDistinct_succ, pDistinct_succ]
      exact mul_le_mul (ih (by omega)) hfactor
        (factor_nonneg (by omega)) (pDistinct_nonneg (by omega))

/-- Union bound for the collision probability. -/
theorem one_sub_pDistinct_le {n k : ℕ} (hn : 0 < n) (h : k ≤ n + 1) :
    1 - pDistinct n k ≤ (k : ℚ) * (k - 1) / (2 * n) := by
  revert h
  induction k with
  | zero => intro _; simp [pDistinct_zero]
  | succ k ih =>
      intro h
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      have hfactor : ((n : ℚ) - k) / n = 1 - (k : ℚ) / n := by
        field_simp
      have hp1 : pDistinct n k ≤ 1 := pDistinct_le_one hn (by omega)
      have hstep : pDistinct n k * ((k : ℚ) / n) ≤ (k : ℚ) / n :=
        mul_le_of_le_one_left (by positivity) hp1
      have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [pDistinct_succ, hfactor, hcast]
      have hgoal : (k : ℚ) * (k - 1) / (2 * n) + k / n
          = (k + 1) * ((k + 1) - 1) / (2 * n) := by
        field_simp
        ring
      calc 1 - pDistinct n k * (1 - (k : ℚ) / n)
          = (1 - pDistinct n k) + pDistinct n k * ((k : ℚ) / n) := by ring
        _ ≤ (k : ℚ) * (k - 1) / (2 * n) + k / n :=
            add_le_add (ih (by omega)) hstep
        _ = (k + 1) * ((k + 1) - 1) / (2 * n) := hgoal

/-- If `k * (k - 1) ≤ n` then distinctness is at least as likely as
a collision. -/
theorem half_le_pDistinct_of_sq_le {n k : ℕ} (hn : 0 < n)
    (h : k ≤ n + 1) (h2 : (k : ℚ) * (k - 1) ≤ n) :
    (1 : ℚ) / 2 ≤ pDistinct n k := by
  have hub := one_sub_pDistinct_le hn h
  have hbound : (k : ℚ) * (k - 1) / (2 * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * n)]
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    linarith
  linarith

/-- Exact threshold for 365 days: 23 people. -/
theorem threshold_365 :
    (1 : ℚ) / 2 < pDistinct 365 22 ∧ pDistinct 365 23 ≤ 1 / 2 :=
  ⟨by norm_num [pDistinct], by norm_num [pDistinct]⟩

/-- 23 is the least number of people with collision probability at
least `1 / 2` for 365 days. -/
theorem threshold_365_least {k : ℕ} (h : pDistinct 365 k ≤ 1 / 2) :
    23 ≤ k := by
  by_contra hk
  have hk : k ≤ 22 := by omega
  have hanti : pDistinct 365 22 ≤ pDistinct 365 k :=
    pDistinct_antitone (by norm_num) (by omega) (by norm_num)
  have := threshold_365.1
  linarith

/-- Exact threshold for 100 days: 13 people. -/
theorem threshold_100 :
    (1 : ℚ) / 2 < pDistinct 100 12 ∧ pDistinct 100 13 ≤ 1 / 2 :=
  ⟨by norm_num [pDistinct], by norm_num [pDistinct]⟩

/-- Exact threshold for 1000 days: 38 people. -/
theorem threshold_1000 :
    (1 : ℚ) / 2 < pDistinct 1000 37 ∧ pDistinct 1000 38 ≤ 1 / 2 :=
  ⟨by norm_num [pDistinct], by norm_num [pDistinct]⟩

#print axioms pDistinct_eq_prod
#print axioms pDistinct_antitone
#print axioms pDistinct_mono_days
#print axioms one_sub_pDistinct_le
#print axioms half_le_pDistinct_of_sq_le
#print axioms threshold_365
#print axioms threshold_365_least
#print axioms threshold_100
#print axioms threshold_1000

end A033810Subcases
