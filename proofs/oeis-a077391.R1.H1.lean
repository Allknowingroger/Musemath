import OMAReductions.R_oeis_a077391_R1
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a077391.R1.H1: hypothesis H1 of reduction oeis-a077391.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the problem
-- brief reporting this target already solved by @faddat via
-- lefttosolve2/open-math-agents PR #212336 (closed, merged
-- 2026-12-06), with proofs/oeis-a077391.R1.H1.lean present on
-- upstream main; PR #108342 for this target is also open
-- (title/state only). No upstream proof or pull request body
-- was read or copied; this is our own proof.
--
-- H1 := a 1 ≠ 0 ∧ a 2 ≠ 0, where `a` is the good-prime search
-- sequence of OEIS A077391. The other hypotheses of the
-- reduction, covering larger n, are not proved here.
--
-- Proof: for n = 1 and n = 2 the digit length is at most 2, so
-- `goodF n n p` takes its stopping branch and is just
-- `decide p.Prime`; the fuel is never limiting. The search
-- for a 1 scans 1, …, 9 and first accepts 2; the search for
-- a 2 scans 10, …, 99 and first accepts 11. Both values are
-- closed by kernel `decide` (no `native_decide`).

namespace OeisA077391H1

open OMA.S_oeis_a077391

/-- The search for `a 1` first accepts `2`. -/
theorem a_one : a 1 = 2 := by decide

/-- The search for `a 2` first accepts `11`. -/
theorem a_two : a 2 = 11 := by decide

/-- Hypothesis `H1` of reduction `oeis-a077391.R1`:
`a 1 ≠ 0 ∧ a 2 ≠ 0`. -/
theorem h1 : a 1 ≠ 0 ∧ a 2 ≠ 0 := by
  rw [a_one, a_two]
  exact ⟨by decide, by decide⟩

end OeisA077391H1

theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 :=
  OeisA077391H1.h1
