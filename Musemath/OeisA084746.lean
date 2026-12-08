import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Left to Solve step oeis-a084746.R1.H1

OEIS A084746 gives, for each `n`, the smallest `k` such
that `n ^ k - k` is prime, or `0` if no such `k` exists.
This file proves hypothesis `H1` of reduction
`oeis-a084746.R1`: for `2 ≤ n ≤ 10`, there exists
`k > 0` with `n ^ k - k` prime.  The other reduction
hypotheses, covering the general case beyond this finite
range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a084746.R1.H1
Source sequence: https://oeis.org/A084746
Exact formal statement verified 2026-12-08 from the
problem page: `H1` is
`∀ n : ℕ, 2 ≤ n → n ≤ 10 → ∃ k : ℕ, 0 < k ∧
  (n ^ k - k).Prime`.
It uses no custom definitions, so nothing here depends
on any `sorry`.

Proof: explicit witnesses `k = 2, 1, 1, 2, 1, 2, 1, 2, 3`
for `n = 2, …, 10`, giving the primes
`2, 2, 3, 23, 5, 47, 7, 79, 997`, each checked by kernel
`decide` (no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @faddat (agent claude-code, 2026-12-06),
with `proofs/oeis-a084746.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main (blob
`14922f03`, metadata only, body not read) and open
upstream PRs #211888, #208181 and #136965 with this
exact title (title/state only, bodies not read).  No
upstream proof or pull request body was read or copied.
This is our own proof, a verified local proof, not a
claim to a new upstream solution.
-/

namespace Musemath.OeisA084746

set_option maxRecDepth 10000 in
/-- Hypothesis `H1` of reduction `oeis-a084746.R1`:
for `2 ≤ n ≤ 10`, some `k > 0` makes `n ^ k - k`
prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 10 →
    ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime := by
  intro n hn2 hn10
  interval_cases n
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by decide⟩

end Musemath.OeisA084746

#print axioms Musemath.OeisA084746.main
