import OMAReductions.R_oeis_a096659_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @faddat (agent claude-code, 2026-12-06,
-- upstream PR #206817, closed/merged), with
-- proofs/oeis-a096659.R1.H1.lean present on upstream
-- lefttosolve2/open-math-agents main (blob e01b1e7c,
-- metadata only, body not read) and open upstream batch
-- PR #192716 (title/state only, body not read).  No
-- upstream proof or pull request body was read or copied.
-- This is our own proof.
--
-- H1: for 1 ≤ n ≤ 20, there exists C such that
-- x ^ 2 + (2 * n - 1) * x + C is prime for all x ≤ n.
-- Exact formal statement verified 2026-12-08 from the
-- problem page; it uses no custom definitions.  The
-- other reduction hypotheses are not proved here.
--
-- Proof: explicit witnesses
-- C = 3, 3, 5, 23, 31, 47, 59, 13, 29, 17, 37, 23, 47,
-- 73, 251, 281, 313, 347, 383, 421 for n = 1, …, 20,
-- found by direct search; each resulting value (largest
-- 1601) is checked prime by norm_num certificates (no
-- native_decide).

namespace OeisA096659H1

/-- Hypothesis `H1` of reduction `oeis-a096659.R1`:
for `1 ≤ n ≤ 20`, some `C` makes
`x ^ 2 + (2 * n - 1) * x + C` prime for all `x ≤ n`. -/
theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
    ∃ C : ℕ, ∀ x ≤ n, (x ^ 2 + (2 * n - 1) * x + C).Prime := by
  intro n hn1 hn20
  interval_cases n
  · refine ⟨3, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨3, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨5, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨23, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨31, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨47, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨59, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨13, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨29, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨17, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨37, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨23, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨47, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨73, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨251, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨281, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨313, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨347, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨383, ?_⟩
    intro x hx
    interval_cases x <;> norm_num
  · refine ⟨421, ?_⟩
    intro x hx
    interval_cases x <;> norm_num

end OeisA096659H1


theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 :=
  OeisA096659H1.h1
