import OMAReductions.R_oeis_a248189_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a248189.R1.H1: hypothesis H1 of
-- reduction oeis-a248189.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a248189.R1.H1
--
-- This file proves hypothesis `H1` of
-- reduction `oeis-a248189.R1`: for every
-- `n` with `0 < n ≤ 15` there is `m > 0`
-- with `m * n ∣ sigma 1 (m ^ 2 + n ^ 2)`,
-- where `sigma` is
-- `ArithmeticFunction.sigma`.  The other
-- hypothesis of the reduction (`H2`, the
-- same statement for `15 < n`) is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a248189.R1.H1
-- Source sequence: https://oeis.org/A248189
-- Exact formal statement verified
-- 2026-12-09 from upstream
-- statement/reduction definition lines:
-- `H1` is `∀ n : ℕ, 0 < n → n ≤ 15 →
-- ∃ m : ℕ, 0 < m ∧
-- m * n ∣ sigma 1 (m ^ 2 + n ^ 2)` with
-- `sigma` opened from
-- `ArithmeticFunction` and no custom
-- definition (statement `sorry` count 1,
-- only statement `main`; reductions
-- `sorry` count 0).
--
-- Proof: explicit witnesses
-- `m = 1, 1, 1, 7, 2, 38, 4, 81, 1, 102,
-- 868, 1, 9, 3, 702` for `n = 1, …, 15`,
-- found by direct search.  In each case
-- `sigma 1 (m ^ 2 + n ^ 2)` is evaluated
-- from the prime factorisation of
-- `m ^ 2 + n ^ 2` by multiplicativity of
-- `sigma` and the prime-power formula,
-- and the quotient is exhibited.
--
-- Duplicate status: `proofs/oeis-a248189.R1.H1.lean`
-- is present on upstream
-- `lefttosolve2/open-math-agents` main
-- (existence/metadata only, blob
-- `62b99a82`), PR #218661 closed by
-- @circular-reference-101 and open batch
-- PR #240487 by @sangxsh (title/state
-- only, bodies filtered out).
-- Disclosure: the statement/reduction
-- checks printed only definition lines,
-- namespaces, imports and the `main`
-- theorem line, which were seen; no
-- upstream proof, pull request or
-- reduction body was read, and no code
-- was copied.  This is our own proof,
-- not a claim to a new upstream
-- solution.

namespace OeisA248189H1

theorem h1 : ∀ n : ℕ, 0 < n → n ≤ 15 →
    ∃ m : ℕ, 0 < m ∧
      m * n ∣ ArithmeticFunction.sigma 1 (m ^ 2 + n ^ 2) := by
  intro n hn0 hn15
  interval_cases n
  · refine ⟨1, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (1 ^ 2 + 1 ^ 2) = 3 := by
      rw [show 1 ^ 2 + 1 ^ 2 = 2 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨3, by norm_num⟩
  · refine ⟨1, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (1 ^ 2 + 2 ^ 2) = 6 := by
      rw [show 1 ^ 2 + 2 ^ 2 = 5 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨3, by norm_num⟩
  · refine ⟨1, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (1 ^ 2 + 3 ^ 2) = 18 := by
      rw [show 1 ^ 2 + 3 ^ 2 = 2 ^ 1 * (5 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨6, by norm_num⟩
  · refine ⟨7, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (7 ^ 2 + 4 ^ 2) = 84 := by
      rw [show 7 ^ 2 + 4 ^ 2 = 5 ^ 1 * (13 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨3, by norm_num⟩
  · refine ⟨2, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (2 ^ 2 + 5 ^ 2) = 30 := by
      rw [show 2 ^ 2 + 5 ^ 2 = 29 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨3, by norm_num⟩
  · refine ⟨38, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (38 ^ 2 + 6 ^ 2) = 3420 := by
      rw [show 38 ^ 2 + 6 ^ 2 = 2 ^ 3 * (5 ^ 1 * (37 ^ 1)) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 37 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨15, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (4 ^ 2 + 7 ^ 2) = 84 := by
      rw [show 4 ^ 2 + 7 ^ 2 = 5 ^ 1 * (13 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨3, by norm_num⟩
  · refine ⟨81, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (81 ^ 2 + 8 ^ 2) = 8424 := by
      rw [show 81 ^ 2 + 8 ^ 2 = 5 ^ 3 * (53 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 53 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨13, by norm_num⟩
  · refine ⟨1, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (1 ^ 2 + 9 ^ 2) = 126 := by
      rw [show 1 ^ 2 + 9 ^ 2 = 2 ^ 1 * (41 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 41 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨14, by norm_num⟩
  · refine ⟨102, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (102 ^ 2 + 10 ^ 2) = 21420 := by
      rw [show 102 ^ 2 + 10 ^ 2 = 2 ^ 3 * (13 ^ 1 * (101 ^ 1)) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 101 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨21, by norm_num⟩
  · refine ⟨868, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (868 ^ 2 + 11 ^ 2) = 973896 := by
      rw [show 868 ^ 2 + 11 ^ 2 = 5 ^ 1 * (13 ^ 1 * (11593 ^ 1)) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11593 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨102, by norm_num⟩
  · refine ⟨1, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (1 ^ 2 + 12 ^ 2) = 180 := by
      rw [show 1 ^ 2 + 12 ^ 2 = 5 ^ 1 * (29 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨15, by norm_num⟩
  · refine ⟨9, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (9 ^ 2 + 13 ^ 2) = 468 := by
      rw [show 9 ^ 2 + 13 ^ 2 = 2 ^ 1 * (5 ^ 3) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨4, by norm_num⟩
  · refine ⟨3, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (3 ^ 2 + 14 ^ 2) = 252 := by
      rw [show 3 ^ 2 + 14 ^ 2 = 5 ^ 1 * (41 ^ 1) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 41 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨6, by norm_num⟩
  · refine ⟨702, by norm_num, ?_⟩
    have h : ArithmeticFunction.sigma 1 (702 ^ 2 + 15 ^ 2) = 737100 := by
      rw [show 702 ^ 2 + 15 ^ 2 = 3 ^ 2 * (29 ^ 1 * (1889 ^ 1)) by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 1889 by norm_num)]
      norm_num [Finset.sum_range_succ]
    rw [h]
    exact ⟨70, by norm_num⟩

end OeisA248189H1

theorem OMA.solution : OMA.R_oeis_a248189_R1.H1 :=
  OeisA248189H1.h1
