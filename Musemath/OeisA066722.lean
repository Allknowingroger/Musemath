import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
# Left to Solve step oeis-a066722.R1.H2

OEIS A066722 lists the numbers that can be written as a sum
of two primes in exactly six ways, counting without order:
`60, 66, 72, 100, 106, 110, 116, 118, 134, 146, 166, 172,
182, 212, 248, 332`. It is conjectured there are no further
terms. This file proves hypothesis `H2` of reduction
`oeis-a066722.R1`: each of the sixteen listed numbers does
have exactly six such representations, where
`goldbachReps n` is the finset of primes `p ≤ n - p` with
`n - p` prime. The other hypothesis, `H1` (no number other
than the sixteen listed has exactly six representations,
the open core), is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a066722.R1.H2
Source sequence: https://oeis.org/A066722
Exact formal statement verified 2026-12-08 from
`statements/oeis-a066722.lean` (blob
`aa681abc1311049a99e97cd85241972c37e6f06b`) and
`reductions/oeis-a066722.R1.lean` (blob
`f52fec68e2c09b7360e243a0081a4d6bbd1002ef`, only the
`H1`/`H2` definitions and the `set_option` line following
them read) in `lefttosolve2/open-math-agents`, where
`H2 := ∀ n : ℕ, (n = 60 ∨ … ∨ n = 332) →
  (goldbachReps n).card = 6`.
The definition `goldbachReps` below replicates the upstream
computable definition exactly; it does not depend on
`sorry` (only the statement file's `main` is `sorry`-proved
upstream, and the reduction file contains no `sorry`).

Computation: `goldbachReps n` is a `Finset.filter` over
`range (n + 1)` with decidable primality tests, so each of
the sixteen cases (largest `n = 332`) is closed by kernel
`decide` (no `native_decide`), with `maxRecDepth` raised
for the filters.

Status note (2026-12-08): duplicate-disclosed. Checking
before proof work found the problem brief reporting this
target already solved by @PhantasticUniverse via
`lefttosolve2/open-math-agents` PR #211768 (closed, merged
2026-12-06). Two further pull requests for this target,
PR #214240 and PR #187378, are open (titles/state only;
bodies were filtered out and not read). The reduction file
also contains an `h2_true` lemma; only the `H1`/`H2`
definitions and the following `set_option` line were read,
not its proof body. No upstream proof or pull request body
was read or copied; this is our own proof, a verified local
proof, not a claim to a new upstream solution.
-/

namespace Musemath.OeisA066722

/-- The primes `p ≤ n - p` with `n - p` prime: the ways of
writing `n` as a sum of two primes, counted without order.
Replicated exactly from the upstream statement file. -/
def goldbachReps (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n - p)

set_option maxRecDepth 1000000 in
/-- Hypothesis `H2` of reduction `oeis-a066722.R1`: each of
the sixteen listed numbers has exactly six Goldbach
representations. -/
theorem main : ∀ n : ℕ,
    (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
      n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332) →
    (goldbachReps n).card = 6 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

end Musemath.OeisA066722

#print axioms Musemath.OeisA066722.main
