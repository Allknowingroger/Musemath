import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice.Nat

/-!
# Left to Solve step oeis-a133411.R1.H1

OEIS A133411: `a(1) = 1`, and `a(n)` is the least highly
composite number that is a proper multiple of `a(n-1)`.
OEIS A019505: `b(1) = 1`, and `b(n)` is the smallest number
with the same number of divisors as `2 * b(n-1)`.  The
conjecture is that every term of A133411 occurs in A019505.
This file proves hypothesis `H1` of reduction
`oeis-a133411.R1`: `b 1 = a 1`.  The other hypotheses of
the reduction are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a133411.R1.H1
Source sequence: https://oeis.org/A133411
Exact formal statement verified 2026-12-08 from the problem
page (`def H1 : Prop := b 1 = a 1`) and the definitions
`IsHC`, `a`, `b` replicated exactly from
`statements/oeis-a133411.lean` in
`lefttosolve2/open-math-agents` (blob
`fa58f55513a50e7257295766ff8449841984416a`).  Both sequences
are `noncomputable` pattern-matching definitions: index `0`
is a junk value `1`, index `1` is `1` by an explicit base
clause, and indices `n + 2` use `sInf` of a set of
candidates.  The definitions do not depend on any `sorry`
(only the upstream statement's `main`, the subsequence
conjecture, is `sorry`-proved); the `sInf` clauses are not
needed for `H1`, since index `1` is settled by the base
clauses alone.  No characterisation of the `sInf` terms
(existence of candidates, minimality) is claimed here.

Status note (2026-12-08): duplicate-disclosed.  Checking
before proof work found the problem brief reporting this
target already solved by @zhoubobby via
`lefttosolve2/open-math-agents` PR #162925 (closed, merged
2026-12-04), and `proofs/oeis-a133411.R1.H1.lean` is on
upstream main (blob `8c6a1ecdf160`, metadata-only code
search).  Exact-title pull requests #219615, #162931 and
#109705 are also closed, and batch PR #188761 is open
(titles/state only).  Disclosure: an exact-title PR search
returned pull request bodies, including the body of
#219615, which described this step as holding by
reflexivity from the base clauses `a 1 = 1` and `b 1 = 1`;
that description was seen.  No upstream proof code was read
or copied; the proof below is the base-clause computation
itself.  This is a verified local proof, not a claim to a
new upstream solution.
-/

namespace Musemath.OeisA133411

/-- Highly composite number: positive, with strictly more
divisors than every smaller positive integer.  Replicated
exactly from the upstream statement file. -/
def IsHC (m : ℕ) : Prop :=
  0 < m ∧ ∀ j, 0 < j → j < m → (Nat.divisors j).card < (Nat.divisors m).card

/-- A133411 with offset 1 (index 0 is junk).  Replicated
exactly from the upstream statement file. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | IsHC m ∧ a (n + 1) ∣ m ∧ a (n + 1) < m}

/-- A019505 with offset 1 (index 0 is junk).  Replicated
exactly from the upstream statement file. -/
noncomputable def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | 0 < m ∧ (Nat.divisors m).card = (Nat.divisors (2 * b (n + 1))).card}

/-- The base clause for A133411: `a 1 = 1`, by definition.
The `sInf` clause for indices `≥ 2` is not involved. -/
theorem a_one : a 1 = 1 := rfl

/-- The base clause for A019505: `b 1 = 1`, by definition.
The `sInf` clause for indices `≥ 2` is not involved. -/
theorem b_one : b 1 = 1 := rfl

/-- Hypothesis `H1` of reduction `oeis-a133411.R1`:
the first terms of A019505 and A133411 agree. -/
theorem main : b 1 = a 1 := by
  rw [b_one, a_one]

end Musemath.OeisA133411
