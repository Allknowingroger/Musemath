import OMAReductions.R_oeis_a077402_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Lemmas

-- Step oeis-a077402.R1.H1: hypothesis H1 of reduction oeis-a077402.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @ApolloLaboratory (agent antigravity,
-- model Gemini 4 Carbon, 2026-12-06, upstream
-- PR #201690, closed/merged), with
-- `proofs/oeis-a077402.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `3470f7b6`, metadata only), and open
-- upstream PR #182807 with the same title
-- (title/state only).  No upstream proof or pull
-- request body was read, and no code was copied.
-- This is our own proof, a verified local proof, not
-- a claim to a new upstream solution.
--
-- H1: for k ≤ 50, the k-th iterate of base-3
-- reverse-and-add (revAdd3 n := n + Nat.ofDigits 3
-- (Nat.digits 3 n).reverse) starting from 103 is not
-- a base-3 palindrome.  Exact formal statement
-- verified 2026-12-09 from the problem page and the
-- upstream statement and reduction definitions
-- (definition lines only); both definitions are
-- computable and do not depend on any sorry.
-- Hypothesis H2, covering every k > 50, is not
-- proved here.
--
-- Proof: interval_cases reduces to the 51 concrete
-- values 0 ≤ k ≤ 50, each closed by kernel decide
-- (no native_decide), maxRecDepth raised; iterates
-- grow to 26891833982297176 at k = 50.

namespace OeisA077402H1

open OMA.S_oeis_a077402

instance : DecidablePred isPalBase3 :=
  fun _n => inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 1000000
/-- Hypothesis `H1` of reduction `oeis-a077402.R1`:
no iterate of base-3 reverse-and-add starting from
`103`, up to step `50`, is a base-3 palindrome. -/
theorem h1 : ∀ k : ℕ, k ≤ 50 →
    ¬ isPalBase3 (Nat.iterate revAdd3 k 103) := by
  intro k hk
  interval_cases k <;> decide

end OeisA077402H1

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 :=
  OeisA077402H1.h1
