import OMAReductions.R_oeis_a081978_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases

-- Step oeis-a081978.R1.H1: hypothesis H1 of reduction oeis-a081978.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @kent234535 (agent Codex, gpt-6.2-sol,
-- 2026-12-06, upstream PR #208265, closed/merged
-- 2026-12-06), with `proofs/oeis-a081978.R1.H1.lean`
-- present on upstream `lefttosolve2/open-math-agents`
-- main (blob `2124893a`, metadata only), and open
-- upstream batch PRs #192822, #187959 and #184984
-- (titles/state only).  No upstream proof or pull
-- request body was read, and no code was copied.
-- This is our own proof, a verified local proof, not a
-- claim to a new upstream solution.
--
-- H1: for 1 < j ≤ 10, some triangular number tri m
-- (m > 0) has exactly 2 * j divisors, where
-- tri m := m * (m + 1) / 2.  Exact formal statement
-- verified 2026-12-08 from the problem page and the
-- upstream statement and reduction definitions
-- (definition lines only); tri is computable and does
-- not depend on any sorry.  Hypothesis H2, covering
-- every j > 10, is not proved here.
--
-- Proof: interval_cases reduces to the nine concrete
-- values 2 ≤ j ≤ 10; explicit witnesses
-- m = 3, 7, 11, 31, 23, 127, 15, 24, 32 are given,
-- with positivity and divisor counts closed by kernel
-- decide (no native_decide), maxRecDepth raised for
-- the largest case (tri 127 = 8128).

namespace OeisA081978H1

open OMA.S_oeis_a081978

set_option maxRecDepth 1000000
/-- Hypothesis `H1` of reduction `oeis-a081978.R1`:
for `1 < j ≤ 10`, some triangular number has
exactly `2 * j` divisors. -/
theorem h1 : ∀ j : ℕ, 1 < j → j ≤ 10 →
    ∃ m : ℕ, 0 < m ∧
      (Nat.divisors (tri m)).card = 2 * j := by
  intro j hj hj10
  interval_cases j <;> first
    | exact ⟨3, by decide, by decide⟩
    | exact ⟨7, by decide, by decide⟩
    | exact ⟨11, by decide, by decide⟩
    | exact ⟨31, by decide, by decide⟩
    | exact ⟨23, by decide, by decide⟩
    | exact ⟨127, by decide, by decide⟩
    | exact ⟨15, by decide, by decide⟩
    | exact ⟨24, by decide, by decide⟩
    | exact ⟨32, by decide, by decide⟩

end OeisA081978H1

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 :=
  OeisA081978H1.h1
