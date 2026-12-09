import OMAReductions.R_oeis_a069804_R1
import Mathlib.Tactic

-- Step oeis-a069804.R1.H1: hypothesis H1 of
-- reduction oeis-a069804.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @ehsanmok (agent
-- claude-code, model claude-opus-5-5,
-- 2026-12-06, upstream PR #85944), with
-- `proofs/oeis-a069804.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main.
-- Disclosure: the proof-file existence check
-- retrieved that file but only its type metadata
-- was printed — no proof lines were seen; no
-- upstream proof or pull request body was read,
-- and no code was copied.  This is our own proof,
-- a verified local proof, not a claim to a new
-- upstream solution.
--
-- H1: each of 3, 5, 7, 11, 191, 797, 929 is
-- palindromic and is the next prime after a
-- palindromic prime.  Exact formal statement
-- verified 2026-12-09 from the problem page and
-- the upstream statement and reduction
-- definitions (definition lines only); the
-- definitions do not depend on any sorry.
-- Hypothesis H2, the converse inclusion, is not
-- proved here.
--
-- Proof: the preceding palindromic primes are
-- 2, 3, 5, 7, 181, 787, 919 respectively;
-- primality and palindromicity are checked by
-- norm_num/decide, and the absence of a prime
-- strictly between each pair by interval_cases
-- and norm_num.

namespace OeisA069804H1

open OMA.S_oeis_a069804

theorem h1 :
    ({3, 5, 7, 11, 191, 797, 929} : Set ℕ) ⊆
      {q : ℕ | IsPalindrome q ∧
        ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧
          IsNextPrime p q} := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by unfold IsPalindrome; decide, 2, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by omega⟩
  · exact ⟨by unfold IsPalindrome; decide, 3, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r; norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 5, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r; norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 7, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 181, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 787, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 919, by norm_num,
      by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩

end OeisA069804H1

theorem OMA.solution : OMA.R_oeis_a069804_R1.H1 :=
  OeisA069804H1.h1
