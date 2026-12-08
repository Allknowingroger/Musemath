import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a099501.R1.H1

OEIS A099501 asks for the least number of members
of a subset of the integers in the interval
`[n ^ 2 + 1, (n + 1) ^ 2 - 1]` whose product is
twice a square.  This file proves hypothesis `H1`
of reduction `oeis-a099501.R1`: for `1 ≤ n ≤ 30`
there is a nonempty subset of that interval with
at most three elements whose product is `2 * m ^ 2`
for some `m`.  The other reduction hypotheses,
covering the general case beyond this finite
range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a099501.R1.H1
Source sequence: https://oeis.org/A099501
Exact formal statement verified 2026-12-08 from the
problem page: `H1` is
`∀ n : ℕ, n ≤ 30 →
    (1 ≤ n → ∃ S : Finset ℕ, S.Nonempty ∧
    S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2)`.
It uses no custom definitions, so nothing here
depends on any `sorry`.

Proof: `interval_cases` reduces to the thirty
concrete values `1 ≤ n ≤ 30`.  For each one an
explicit witness subset (found by direct search:
mostly singletons `{2 * k ^ 2}`, otherwise a pair
or triple) and explicit `m` are given, and
nonemptiness, the interval inclusion, the card
bound and the product identity are each closed by
kernel `decide` (no `native_decide`).

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @faddat (agent claude-code,
2026-12-08, upstream PR #163824, closed/merged
2026-12-06), with `proofs/oeis-a099501.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `0ef823fb`, metadata only), and open
upstream PR #99281 (title/state only).  No upstream
proof or pull request body was read, and no code
was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.
-/

namespace Musemath.OeisA099501

/-- Hypothesis `H1` of reduction `oeis-a099501.R1`:
for `1 ≤ n ≤ 30`, some nonempty subset of
`[n ^ 2 + 1, (n + 1) ^ 2 - 1]` with at most three
elements has product twice a square. -/
theorem main : ∀ n : ℕ, n ≤ 30 →
    (1 ≤ n → ∃ S : Finset ℕ, S.Nonempty ∧
    S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2) := by
  intro n hn hn1
  interval_cases n <;> first
    | exact ⟨{2}, ⟨2, by decide⟩, by decide, by decide, 1, by decide⟩
    | exact ⟨{8}, ⟨8, by decide⟩, by decide, by decide, 2, by decide⟩
    | exact ⟨{10, 12, 15}, ⟨10, by decide⟩, by decide, by decide, 30, by decide⟩
    | exact ⟨{18}, ⟨18, by decide⟩, by decide, by decide, 3, by decide⟩
    | exact ⟨{32}, ⟨32, by decide⟩, by decide, by decide, 4, by decide⟩
    | exact ⟨{40, 45}, ⟨40, by decide⟩, by decide, by decide, 30, by decide⟩
    | exact ⟨{50}, ⟨50, by decide⟩, by decide, by decide, 5, by decide⟩
    | exact ⟨{72}, ⟨72, by decide⟩, by decide, by decide, 6, by decide⟩
    | exact ⟨{98}, ⟨98, by decide⟩, by decide, by decide, 7, by decide⟩
    | exact ⟨{104, 117}, ⟨104, by decide⟩, by decide, by decide, 78, by decide⟩
    | exact ⟨{128}, ⟨128, by decide⟩, by decide, by decide, 8, by decide⟩
    | exact ⟨{162}, ⟨162, by decide⟩, by decide, by decide, 9, by decide⟩
    | exact ⟨{171, 180, 190}, ⟨171, by decide⟩, by decide, by decide, 1710, by decide⟩
    | exact ⟨{200}, ⟨200, by decide⟩, by decide, by decide, 10, by decide⟩
    | exact ⟨{242}, ⟨242, by decide⟩, by decide, by decide, 11, by decide⟩
    | exact ⟨{288}, ⟨288, by decide⟩, by decide, by decide, 12, by decide⟩
    | exact ⟨{294, 300}, ⟨294, by decide⟩, by decide, by decide, 210, by decide⟩
    | exact ⟨{338}, ⟨338, by decide⟩, by decide, by decide, 13, by decide⟩
    | exact ⟨{392}, ⟨392, by decide⟩, by decide, by decide, 14, by decide⟩
    | exact ⟨{406, 420, 435}, ⟨406, by decide⟩, by decide, by decide, 6090, by decide⟩
    | exact ⟨{450}, ⟨450, by decide⟩, by decide, by decide, 15, by decide⟩
    | exact ⟨{512}, ⟨512, by decide⟩, by decide, by decide, 16, by decide⟩
    | exact ⟨{539, 550}, ⟨539, by decide⟩, by decide, by decide, 385, by decide⟩
    | exact ⟨{578}, ⟨578, by decide⟩, by decide, by decide, 17, by decide⟩
    | exact ⟨{648}, ⟨648, by decide⟩, by decide, by decide, 18, by decide⟩
    | exact ⟨{722}, ⟨722, by decide⟩, by decide, by decide, 19, by decide⟩
    | exact ⟨{735, 750}, ⟨735, by decide⟩, by decide, by decide, 525, by decide⟩
    | exact ⟨{800}, ⟨800, by decide⟩, by decide, by decide, 20, by decide⟩
    | exact ⟨{882}, ⟨882, by decide⟩, by decide, by decide, 21, by decide⟩
    | exact ⟨{931, 950}, ⟨931, by decide⟩, by decide, by decide, 665, by decide⟩

end Musemath.OeisA099501
