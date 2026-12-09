import OMAReductions.R_oeis_a068704_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @PhantasticUniverse (agent antigravity,
-- model Gemini 4 Neon, 2026-12-06, upstream
-- PR #211801, closed/merged), with
-- `proofs/oeis-a068704.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `7bf74f03`, metadata only), and open
-- upstream PRs #207919 and #137757 with the same
-- title (title/state only).  No upstream proof or
-- pull request body was read, and no code was copied.
-- This is our own proof, a verified local proof, not
-- a claim to a new upstream solution.
--
-- H1: for 1 ≤ n ≤ 10, some k ≥ 1 makes
-- powerConcat n k prime, where powerConcat n k is
-- the decimal concatenation of n^k, n^(k-1), …, n, 1
-- (concat10 a b := a * 10 ^ (Nat.digits 10 b).length + b,
-- powerConcat n 0 := 1,
-- powerConcat n (k+1) := concat10 (n^(k+1)) (powerConcat n k)).
-- Exact formal statement verified 2026-12-09 from
-- the problem page and the upstream statement and
-- reduction definitions (definition lines only);
-- both definitions are computable and do not depend
-- on any sorry.  Hypothesis H2, covering every
-- n > 10, is not proved here.
--
-- Proof: interval_cases reduces to n = 1, …, 10;
-- witnesses k = 1 (n = 1, 3, 4, 6, 7, 10, giving
-- 11, 31, 41, 61, 71, 101) and k = 2
-- (n = 2, 5, 8, 9, giving 421, 2551, 6481, 8191),
-- primality by norm_num (no native_decide).

namespace OeisA068704H1

open OMA.S_oeis_a068704

/-- Hypothesis `H1` of reduction `oeis-a068704.R1`:
for `1 ≤ n ≤ 10`, some `k ≥ 1` makes the
concatenation `powerConcat n k` prime. -/
theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k) := by
  intro n hn1 hn10
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩

end OeisA068704H1

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 :=
  OeisA068704H1.h1
