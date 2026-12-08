import Mathlib.Data.Nat.Prime.Basic

/-!
# Left to Solve step oeis-a077391.R1.H1

OEIS A077391 lists, for each `n`, the smallest `n`-digit prime
that stays prime when the outer digits are repeatedly deleted
(until a one- or two-digit prime is reached), or `0` if there
is no such prime; it is conjectured that no term is `0`. This
file proves hypothesis `H1` of reduction `oeis-a077391.R1`:
`a 1 ≠ 0 ∧ a 2 ≠ 0`. The other hypotheses of the reduction,
covering larger `n`, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a077391.R1.H1
Source sequence: https://oeis.org/A077391
Exact formal statement verified 2026-12-08 from
`statements/oeis-a077391.lean` (blob
`3f44f2e6b0f3dda4cf36bb8c73c16f95bf3c94fe`) in
`lefttosolve2/open-math-agents`, with `H1` as stated on the
problem page: `def H1 : Prop := a 1 ≠ 0 ∧ a 2 ≠ 0`. The
definitions `goodF` and `a` below replicate the upstream
computable definitions exactly; they do not depend on
`sorry` (only the statement file's `main` is `sorry`-proved
upstream).

Fuel check: `a n` searches with `goodF n n`. For `n = 1` and
`n = 2` the length is at most `2`, so `goodF` takes its
stopping branch (`decide p.Prime`) immediately and the fuel
is never the limiting factor — there is no fuel-truncation
effect on these two values. The search for `a 1` scans
`1, …, 9` and first accepts the prime `2`; the search for
`a 2` scans `10, …, 99` and first accepts the prime `11`.
Both values are closed by kernel `decide` (no
`native_decide`).

Status note (2026-12-08): duplicate-disclosed. Checking
before proof work found the problem brief reporting this
target already solved by @faddat via
`lefttosolve2/open-math-agents` PR #212336 (closed, merged
2026-12-06), and `proofs/oeis-a077391.R1.H1.lean` is present
on upstream main (blob
`f53ac722180ecd03c83b67a246aec588314fff80`, metadata-only
code search). A further pull request for this target,
PR #108342, is open (title/state only). No upstream proof
or pull request body was read or copied; this is our own
proof, a verified local proof, not a claim to a new
upstream solution.
-/

namespace Musemath.OeisA077391

/-- `goodF fuel n p`: `p` is read as a string of length `n`.
It must be prime, and after removing the first and last
digit (giving a string of length `n - 2`) the result must
again be good, stopping once the length is at most `2`.
Replicated exactly from the upstream statement file. -/
def goodF : ℕ → ℕ → ℕ → Bool
  | 0, _, p => decide p.Prime
  | k + 1, n, p =>
    if n ≤ 2 then decide p.Prime
    else decide p.Prime && goodF k (n - 2) ((p / 10) % 10 ^ (n - 2))

/-- A077391: the smallest `n`-digit good prime, or `0` if
there is none. Replicated exactly from the upstream
statement file. -/
def a (n : ℕ) : ℕ :=
  ((List.range (9 * 10 ^ (n - 1))).find? (fun k => goodF n n (10 ^ (n - 1) + k))).elim 0
    (fun k => 10 ^ (n - 1) + k)

/-- The search for `a 1` first accepts `2`. -/
theorem a_one : a 1 = 2 := by decide

/-- The search for `a 2` first accepts `11`. -/
theorem a_two : a 2 = 11 := by decide

/-- Hypothesis `H1` of reduction `oeis-a077391.R1`:
`a 1 ≠ 0 ∧ a 2 ≠ 0`. -/
theorem main : a 1 ≠ 0 ∧ a 2 ≠ 0 := by
  rw [a_one, a_two]
  exact ⟨by decide, by decide⟩

end Musemath.OeisA077391

#print axioms Musemath.OeisA077391.main
