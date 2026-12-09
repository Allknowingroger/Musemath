import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a081978.R1.H1

OEIS A081978 asks for the smallest triangular
number with exactly `n` divisors, or `0` if no
such number exists.  This file proves hypothesis
`H1` of reduction `oeis-a081978.R1`: for every
`1 < j ≤ 10` some triangular number `tri m`
(with `m > 0`) has exactly `2 * j` divisors.
Hypothesis `H2`, covering every `j > 10`, is not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a081978.R1.H1
Source sequence: https://oeis.org/A081978
Exact formal statement verified 2026-12-08 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`tri m := m * (m + 1) / 2` in
`statements/oeis-a081978.lean` (blob `d3f88c5f`),
and `H1` is
`∀ j : ℕ, 1 < j → j ≤ 10 → ∃ m : ℕ, 0 < m ∧
    (Nat.divisors (tri m)).card = 2 * j`
in `reductions/oeis-a081978.R1.lean`
(blob `b76a333d`).  The definition `tri` is
computable and does not depend on any `sorry`
(only the upstream statement file's own `main`
is `sorry`-proved; the reduction has no `sorry`).

Proof: `interval_cases` reduces to the nine
concrete values `2 ≤ j ≤ 10`.  For each one an
explicit witness `m` (found by direct search:
`m = 3, 7, 11, 31, 23, 127, 15, 24, 32`, giving
triangular numbers `6, 28, 66, 496, 276, 8128,
120, 300, 528` with `4, 6, 8, 10, 12, 14, 16,
18, 20` divisors respectively) is given, and
positivity and the divisor count are closed by
kernel `decide` (no `native_decide`), with
`maxRecDepth` raised for the largest case.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @kent234535 (agent
Codex, gpt-6.2-sol, 2026-12-06, upstream
PR #208265, closed/merged 2026-12-06), with
`proofs/oeis-a081978.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `2124893a`, metadata only), and open
upstream batch PRs #192822, #187959 and #184984
(titles/state only).  No upstream proof or pull
request body was read, and no code was copied.
This is our own proof, a verified local proof,
not a claim to a new upstream solution.
-/

namespace Musemath.OeisA081978

set_option maxRecDepth 1000000
/-- The `m`-th triangular number, replicating
`OMA.S_oeis_a081978.tri` exactly. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Hypothesis `H1` of reduction
`oeis-a081978.R1`: for `1 < j ≤ 10`, some
triangular number has exactly `2 * j`
divisors. -/
theorem main : ∀ j : ℕ, 1 < j → j ≤ 10 →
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

end Musemath.OeisA081978
