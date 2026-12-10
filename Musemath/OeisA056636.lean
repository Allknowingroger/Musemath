import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a056636.R1.H1

This file proves hypothesis `H1` of reduction
`oeis-a056636.R1`: every listed term of OEIS
A056636 is even, i.e. for every index `i` within
the list `terms`, `Even (terms.getD i 0)`. The
sequence lists, for `n = 0, ..., 45`, the
conjecturally largest even integer that is a sum
of two primes in at most `n` ways. The other
hypotheses (`H2`, that the number of ways for
each listed value is at most its index, and
`H3`, that every larger even number has more
ways) are not proved here.

Problem page:
https://lefttosolve.com/p/oeis-a056636.R1.H1
Source sequence: https://oeis.org/A056636
Exact formal statement verified 2026-12-10
from upstream statement/reduction definition
lines only: `terms` is as replicated below and
`H1` is `∀ i : ℕ, i < terms.length →
Even (terms.getD i 0)` (statement `sorry`
count 1, only statement `main`; reductions
`sorry` count 0).

Proof: `terms` has 46 entries; case-split on
the index and check each entry is even by
kernel `decide`.

Duplicate status:
`proofs/oeis-a056636.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 286 chars,
`sorry` count 0), and exact-title pull request
#221661 by @lastguru-net is closed and merged
(title/state/author only, body filtered out).
Disclosure: the statement/reduction checks
printed definition lines, namespaces, imports,
doc comments and `main`/`H1`/`H2`/`H3` types,
including the statement `sorry` line; the
reduction proof lines were suppressed and not
read. No upstream proof, pull request or
reduction proof body was read, and no code was
copied. This is our own proof, not a claim to
a new upstream solution.
-/

namespace Musemath.OeisA056636

/-- The listed terms a(0), ..., a(45) of A056636. -/
def terms : List ℕ :=
  [2, 12, 68, 128, 152, 188, 332, 398, 398, 488, 632, 692, 692, 992, 992, 992, 1112, 1112,
    1412, 1412, 1448, 1718, 1718, 1718, 1718, 2048, 2252, 2252, 2672, 2672, 2672, 2936, 2936,
    2936, 2978, 3092, 3092, 3218, 3272, 3296, 3632, 3632, 3754, 4022, 4058, 4412]

theorem main : ∀ i : ℕ, i < terms.length → Even (terms.getD i 0) := by
  intro i hi
  have hi46 : i < 46 := hi
  interval_cases i <;> decide

#print axioms main

end Musemath.OeisA056636
