import OMAReductions.R_oeis_a225053_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step oeis-a225053.R1.H2: hypothesis H2 of reduction oeis-a225053.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found no
-- proofs/oeis-a225053.R1.H2.lean on upstream main
-- (metadata-only code search for a225053 returned only the
-- statement and reduction files). No upstream proof body
-- was read or copied; this is our own proof.
--
-- H2 := ∀ z : ℤ, tower 3 ≠ z
-- where tower 0 = 1 and tower (n + 1) = Real.exp (tower n),
-- so tower 3 = e^(e^e) ≈ 3814279.104. The general
-- conjecture that no power tower of e's is an integer
-- remains open; only the third tower is handled here.
--
-- Proof: locate tower 3 between 3814279 and 3814280.
-- This needs e^e to about eight decimals, since
-- log 3814279 = 15.1542622140... and
-- e^e = 15.1542622414... . We prove
-- 15.15426222 < e^e < 15.1542623 and then
-- 3814279 < e^(e^e) < 3814280 by splitting each exponent
-- into an integer part (bounded using Mathlib's
-- 2.7182818283 < e < 2.7182818286) and a fractional part
-- in [0, 1] (bounded by a Taylor partial sum, with
-- Real.exp_bound' for the upper tail). The resulting
-- rational comparisons are checked by norm_num.

namespace OeisA225053H2

open OMA.S_oeis_a225053

/-- Lower bound for `exp (n + x)` from Mathlib's lower bound
for `e` and a Taylor partial sum for `exp x`. -/
private lemma exp_int_add_lower {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (k : ℕ) :
    (2.7182818283 : ℝ) ^ n *
        (∑ m ∈ Finset.range k, x ^ m / m.factorial) <
      Real.exp (n + x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_pos]
  have hsum_pos : 0 < ∑ m ∈ Finset.range k, x ^ m / m.factorial := by
    apply Finset.sum_pos'
    · intro m _
      positivity
    · exact ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have hpow : (2.7182818283 : ℝ) ^ n < Real.exp 1 ^ n :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hn.ne'
  have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  calc (2.7182818283 : ℝ) ^ n *
          (∑ m ∈ Finset.range k, x ^ m / m.factorial)
      < Real.exp 1 ^ n *
          (∑ m ∈ Finset.range k, x ^ m / m.factorial) :=
        mul_lt_mul_of_pos_right hpow hsum_pos
    _ ≤ Real.exp (n : ℝ) * Real.exp x := by
        rw [hexpn]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg hx k) (by positivity)
    _ = Real.exp (n + x) := by rw [← Real.exp_add]

/-- Upper bound for `exp (n + x)` from Mathlib's upper bound
for `e` and a Taylor partial sum plus tail bound for
`exp x`, for `x ∈ [0, 1]`. -/
private lemma exp_int_add_upper {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 0 < k) :
    Real.exp (n + x) <
      (2.7182818286 : ℝ) ^ n *
        ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
          x ^ k * (k + 1) / (k.factorial * k)) := by
  have hpow : Real.exp 1 ^ n < (2.7182818286 : ℝ) ^ n :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hn.ne'
  have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  have htail_pos : 0 < (∑ m ∈ Finset.range k, x ^ m / m.factorial) +
      x ^ k * (k + 1) / (k.factorial * k) := by
    have h1 : (0 : ℝ) ≤ x ^ k * (k + 1) / (k.factorial * k) := by
      positivity
    have h2 : 0 < ∑ m ∈ Finset.range k, x ^ m / m.factorial := by
      apply Finset.sum_pos'
      · intro m _
        positivity
      · exact ⟨0, Finset.mem_range.mpr hk, by simp⟩
    linarith
  calc Real.exp (n + x) = Real.exp (n : ℝ) * Real.exp x := by
        rw [Real.exp_add]
    _ ≤ Real.exp 1 ^ n *
          ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
            x ^ k * (k + 1) / (k.factorial * k)) := by
        rw [hexpn]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_bound' hx0 hx1 hk) (by positivity)
    _ < (2.7182818286 : ℝ) ^ n *
          ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
            x ^ k * (k + 1) / (k.factorial * k)) :=
        mul_lt_mul_of_pos_right hpow htail_pos

/-- Tight bounds `15.15426222 < e^e < 15.1542623`. -/
private lemma tower_two_bounds_tight :
    15.15426222 < tower 2 ∧ tower 2 < 15.1542623 := by
  constructor
  · have h1 : Real.exp (2.7182818283 : ℝ) < tower 2 :=
      Real.exp_lt_exp.mpr Real.exp_one_gt_d9
    have h2 : (15.15426222 : ℝ) < Real.exp (2.7182818283 : ℝ) := by
      have h := exp_int_add_lower (n := 2) (by norm_num)
        (x := 0.7182818283) (by norm_num) 13
      have hnum : (15.15426222 : ℝ) <
          (2.7182818283 : ℝ) ^ 2 *
            (∑ m ∈ Finset.range 13,
              (0.7182818283 : ℝ) ^ m / m.factorial) := by
        norm_num [Finset.sum_range_succ]
      have heq : ((2 : ℕ) : ℝ) + 0.7182818283 = 2.7182818283 := by norm_num
      rw [heq] at h
      exact lt_trans hnum h
    exact lt_trans h2 h1
  · have h1 : tower 2 < Real.exp (2.7182818286 : ℝ) :=
      Real.exp_lt_exp.mpr Real.exp_one_lt_d9
    have h2 : Real.exp (2.7182818286 : ℝ) < 15.1542623 := by
      have h := exp_int_add_upper (n := 2) (by norm_num)
        (x := 0.7182818286) (by norm_num) (by norm_num)
        (k := 13) (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 2 *
            ((∑ m ∈ Finset.range 13,
              (0.7182818286 : ℝ) ^ m / m.factorial) +
              (0.7182818286 : ℝ) ^ 13 * (((13 : ℕ) : ℝ) + 1) /
                (Nat.factorial 13 * ((13 : ℕ) : ℝ))) < 15.1542623 := by
        norm_num [Finset.sum_range_succ]
      have heq : ((2 : ℕ) : ℝ) + 0.7182818286 = 2.7182818286 := by norm_num
      rw [heq] at h
      exact lt_trans h hnum
    exact lt_trans h1 h2

/-- `3814279 < e^(e^e) < 3814280`. -/
private lemma tower_three_bounds :
    3814279 < tower 3 ∧ tower 3 < 3814280 := by
  obtain ⟨hlo, hhi⟩ := tower_two_bounds_tight
  constructor
  · have h1 : Real.exp (15.15426222 : ℝ) < tower 3 :=
      Real.exp_lt_exp.mpr hlo
    have h2 : (3814279 : ℝ) < Real.exp (15.15426222 : ℝ) := by
      have h := exp_int_add_lower (n := 15) (by norm_num)
        (x := 0.15426222) (by norm_num) 9
      have hnum : (3814279 : ℝ) <
          (2.7182818283 : ℝ) ^ 15 *
            (∑ m ∈ Finset.range 9,
              (0.15426222 : ℝ) ^ m / m.factorial) := by
        norm_num [Finset.sum_range_succ]
      have heq : ((15 : ℕ) : ℝ) + 0.15426222 = 15.15426222 := by norm_num
      rw [heq] at h
      exact lt_trans hnum h
    exact lt_trans h2 h1
  · have h1 : tower 3 < Real.exp (15.1542623 : ℝ) :=
      Real.exp_lt_exp.mpr hhi
    have h2 : Real.exp (15.1542623 : ℝ) < 3814280 := by
      have h := exp_int_add_upper (n := 15) (by norm_num)
        (x := 0.1542623) (by norm_num) (by norm_num)
        (k := 9) (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 15 *
            ((∑ m ∈ Finset.range 9,
              (0.1542623 : ℝ) ^ m / m.factorial) +
              (0.1542623 : ℝ) ^ 9 * (((9 : ℕ) : ℝ) + 1) /
                (Nat.factorial 9 * ((9 : ℕ) : ℝ))) < 3814280 := by
        norm_num [Finset.sum_range_succ]
      have heq : ((15 : ℕ) : ℝ) + 0.1542623 = 15.1542623 := by norm_num
      rw [heq] at h
      exact lt_trans h hnum
    exact lt_trans h1 h2

end OeisA225053H2

theorem OMA.solution : OMA.R_oeis_a225053_R1.H2 := by
  intro z h
  obtain ⟨hlo, hhi⟩ := OeisA225053H2.tower_three_bounds
  have h1 : (3814279 : ℝ) < z := by rw [← h]; exact hlo
  have h2 : (z : ℝ) < 3814280 := by rw [← h]; exact hhi
  have h1' : 3814279 < z := by exact_mod_cast h1
  have h2' : z < 3814280 := by exact_mod_cast h2
  omega
