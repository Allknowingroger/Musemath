import OMAReductions.R_oeis_a236192_R1

-- Step oeis-a236192.R1.H1: hypothesis H1 of
-- reduction oeis-a236192.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found a discrepancy — the problem page shows no
-- proved credit for this step, yet
-- `proofs/oeis-a236192.R1.H1.lean` is present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `2d1b7d64`, metadata only), with upstream
-- PR #174048 open and batch PR #174036 closed
-- (title/state only).  This is therefore disclosed
-- as a duplicate regardless.  No upstream proof or
-- pull request body was read, and no code was
-- copied.  This is our own proof, a verified local
-- proof, not a claim to a new upstream solution.
--
-- H1: for every n ≤ 100 with 370 < n, some k is
-- counted by A236192 at n.  The hypotheses are
-- contradictory, so H1 holds vacuously.  Exact
-- formal statement verified 2026-12-09 from the
-- problem page and the upstream statement and
-- reduction definitions (definition lines only);
-- the definitions do not depend on any sorry.
-- Hypothesis H2, covering every n > 100 with
-- 370 < n, is not proved here.
--
-- Proof: n ≤ 100 and 370 < n are contradictory,
-- so omega closes the goal.

namespace OeisA236192H1

open OMA.S_oeis_a236192

theorem h1 : ∀ n : ℕ, n ≤ 100 → 370 < n →
    ∃ k : ℕ, Counted n k := by
  intro n h1 h2
  omega

end OeisA236192H1

theorem OMA.solution : OMA.R_oeis_a236192_R1.H1 :=
  OeisA236192H1.h1
