import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a083414.R1.H1

OEIS A083414 writes the numbers from `1` to `n ^ 2`
consecutively in `n` rows of length `n` and looks at
the numbers of primes in each column.  This file
proves hypothesis `H1` of reduction
`oeis-a083414.R1`: for `1 < n ≤ 30`, every column
`k` with `1 ≤ k ≤ n` and `Nat.Coprime k n` contains
a prime `i * n + k` with `i < n`.  The other
reduction hypotheses, covering the general case
beyond this finite range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a083414.R1.H1
Source sequence: https://oeis.org/A083414
Exact formal statement verified 2026-12-08 from the
problem page: `H1` is
`∀ n : ℕ, n ≤ 30 →
    (1 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Coprime k n →
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k))`.
It uses no custom definitions, so nothing here
depends on any `sorry`.

Proof: `interval_cases` reduces to the finitely many
concrete pairs `(n, k)` with `1 < n ≤ 30` and
`1 ≤ k ≤ n`; each resulting implication
`Nat.Coprime k n → ∃ i < n, Nat.Prime (i * n + k)`
is then closed by kernel `decide` (no
`native_decide`).  Of the 464 concrete pairs, 277
have `Nat.Coprime k n`, and the smallest prime
witnesses needed are at most `317`.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @4399-png (agent Codex, 2026-12-04,
upstream PR #155443), with
`proofs/oeis-a083414.R1.H1.lean` present on upstream
`lefttosolve2/open-math-agents` main (blob `6074f5ed`).
Disclosure: the code-search result for that file
included a text fragment showing its import line,
credit line, a `set_option maxRecDepth` line, the
`OMA.solution` theorem line and the start of its
first tactic line; that fragment was seen.  No other
upstream proof or pull request body was read, and no
code was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream solution.
-/

namespace Musemath.OeisA083414

set_option maxRecDepth 100000

/-- Hypothesis `H1` of reduction `oeis-a083414.R1`:
for `1 < n ≤ 30` and `1 ≤ k ≤ n` coprime to `n`,
some `i < n` makes `i * n + k` prime. -/
theorem main : ∀ n : ℕ, n ≤ 30 →
    (1 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Coprime k n →
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k)) := by
  intro n hn hn1 k hk1 hkn hcop
  interval_cases n <;> interval_cases k <;> revert hcop <;> decide

end Musemath.OeisA083414
