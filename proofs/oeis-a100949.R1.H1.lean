import OMAReductions.R_oeis_a100949_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a100949.R1.H1: hypothesis H1 of
-- reduction oeis-a100949.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found
-- the problem page reporting this step already
-- proved, credited to @Hashflower (2026-11-30,
-- upstream PR #113986, closed/merged), with
-- `proofs/oeis-a100949.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `e2d677d8`, metadata only).  No upstream
-- proof or pull request body was read, and no code
-- was copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream
-- solution.
--
-- H1: for every n ≤ 50 with 10 < n, 0 < a n, where
-- a n counts primes p < n with n - p semiprime
-- (cardFactors (n - p) = 2).  Exact formal
-- statement verified 2026-12-09 from the problem
-- page and the upstream statement and reduction
-- definitions (definition lines only); the
-- definitions do not depend on any sorry.
-- Hypothesis H2, covering every n > 50, is not
-- proved here.
--
-- Proof: for each 11 ≤ n ≤ 50 an explicit prime
-- p < n is exhibited with n - p a product of two
-- primes, so cardFactors (n - p) = 2 and p lies
-- in the filtered finset defining a n.

namespace OeisA100949H1

open OMA.S_oeis_a100949

private lemma isSemiprime_mul {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) :
    IsSemiprime (q * r) := by
  unfold IsSemiprime
  rw [ArithmeticFunction.cardFactors_mul
      hq.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hq,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hr]

private lemma pos_of_witness {n p : ℕ} (hp : p < n)
    (hprime : p.Prime)
    (hsemi : IsSemiprime (n - p)) : 0 < a n := by
  rw [a, Finset.card_pos]
  refine ⟨p, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hp, hprime, hsemi⟩

theorem h1 : OMA.R_oeis_a100949_R1.H1 := by
  intro n hn50 hn10
  interval_cases n
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 3) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 3) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 13) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 13) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 23) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 23) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 11) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)

end OeisA100949H1

theorem OMA.solution : OMA.R_oeis_a100949_R1.H1 :=
  OeisA100949H1.h1
