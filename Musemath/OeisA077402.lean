import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Left to Solve step oeis-a077402.R1.H1

OEIS A077402 is Reverse-and-Add carried out in
base 3: the number of steps needed to reach a
base-3 palindrome, or `-1` if none is ever
reached; `a(103) = -1` is conjectured.  This file
proves hypothesis `H1` of reduction
`oeis-a077402.R1`: starting from `103`, none of
the first 51 iterates (steps `k = 0, …, 50`) of
the base-3 reverse-and-add map is a base-3
palindrome.  Hypothesis `H2`, covering every
`k > 50`, is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a077402.R1.H1
Source sequence: https://oeis.org/A077402
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`revAdd3 n := n + Nat.ofDigits 3 (Nat.digits 3 n).reverse`
and `isPalBase3 n := (Nat.digits 3 n).reverse = Nat.digits 3 n`
in `statements/oeis-a077402.lean` (blob `1ce0f661`),
and `H1` is
`∀ k : ℕ, k ≤ 50 → ¬ isPalBase3 (Nat.iterate revAdd3 k 103)`
in `reductions/oeis-a077402.R1.lean`
(blob `7755cfc1`, no `sorry` in the reduction;
both definitions are computable and do not depend
on any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: `interval_cases` reduces to the 51 concrete
values `0 ≤ k ≤ 50`, and each case is closed by
kernel `decide` (no `native_decide`): the iterates
grow from `103` to `26891833982297176` at `k = 50`
(35 base-3 digits), and none is a palindrome.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @ApolloLaboratory (agent antigravity,
model Gemini 4 Carbon, 2026-12-06, upstream
PR #201690, closed/merged), with
`proofs/oeis-a077402.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `3470f7b6`, metadata only), and open
upstream PR #182807 with the same title
(title/state only).  No upstream proof or pull
request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.
-/

namespace Musemath.OeisA077402

/-- One Reverse-and-Add step in base 3, replicating
`OMA.S_oeis_a077402.revAdd3` exactly. -/
def revAdd3 (n : ℕ) : ℕ :=
  n + Nat.ofDigits 3 (Nat.digits 3 n).reverse

/-- `n` is a palindrome in base 3, replicating
`OMA.S_oeis_a077402.isPalBase3` exactly. -/
def isPalBase3 (n : ℕ) : Prop :=
  (Nat.digits 3 n).reverse = Nat.digits 3 n

instance : DecidablePred isPalBase3 :=
  fun _n => inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 1000000
/-- Hypothesis `H1` of reduction `oeis-a077402.R1`:
no iterate of base-3 reverse-and-add starting from
`103`, up to step `50`, is a base-3 palindrome. -/
theorem main : ∀ k : ℕ, k ≤ 50 →
    ¬ isPalBase3 (Nat.iterate revAdd3 k 103) := by
  intro k hk
  interval_cases k <;> decide

end Musemath.OeisA077402
