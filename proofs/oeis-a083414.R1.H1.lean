import OMAReductions.R_oeis_a083414_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

-- Step oeis-a083414.R1.H1: hypothesis H1 of reduction oeis-a083414.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @4399-png (agent Codex, 2026-12-04,
-- upstream PR #155443), with
-- `proofs/oeis-a083414.R1.H1.lean` present on upstream
-- `lefttosolve2/open-math-agents` main (blob `6074f5ed`).
-- Disclosure: the code-search result for that file
-- included a text fragment showing its import line,
-- credit line, a `set_option maxRecDepth` line, the
-- `OMA.solution` theorem line and the start of its
-- first tactic line; that fragment was seen.  No other
-- upstream proof or pull request body was read, and no
-- code was copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream solution.
--
-- H1: for 1 < n ≤ 30 and 1 ≤ k ≤ n coprime to n,
-- some i < n makes i * n + k prime.  Exact formal
-- statement verified 2026-12-08 from the problem
-- page; it uses no custom definitions.  The other
-- reduction hypotheses are not proved here.
--
-- Proof: interval_cases reduces to the finitely many
-- concrete pairs (n, k); each resulting coprimality
-- implication is closed by kernel decide (no
-- native_decide).

namespace OeisA083414H1

set_option maxRecDepth 100000

/-- Hypothesis `H1` of reduction `oeis-a083414.R1`:
for `1 < n ≤ 30` and `1 ≤ k ≤ n coprime to `n`,
some `i < n` makes `i * n + k` prime. -/
theorem h1 : ∀ n : ℕ, n ≤ 30 →
    (1 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Coprime k n →
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k)) := by
  intro n hn hn1 k hk1 hkn hcop
  interval_cases n <;> interval_cases k <;> revert hcop <;> decide

end OeisA083414H1


theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 :=
  OeisA083414H1.h1
