import Mathlib.Tactic

/-!
# Left to Solve step oeis-a063897.R1.H1

OEIS A063897: `a(n)` is the least `k` such that
`k - F_j` is prime for all `j = 0, …, n`, where
`F_j = 2^(2^j) + 1` are the Fermat numbers.  This
file proves hypothesis `H1` of reduction
`oeis-a063897.R1`: for every `n ≤ 4`, some `k`
exceeds each `F_j` for `j ≤ n` with every
`k - F_j` prime.  Hypothesis `H2`, covering every
`n > 4` — the open tail — is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a063897.R1.H1
Source sequence: https://oeis.org/A063897
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`F j` is `2 ^ 2 ^ j + 1` in
`statements/oeis-a063897.lean` (blob `a4d038cf`),
and `H1` is the statement above in
`reductions/oeis-a063897.R1.lean` (blob
`4055b7f9`, no `sorry` in the reduction; the
definitions do not depend on any `sorry` — only
the upstream statement file's own `main` is
`sorry`-proved).

Proof: `F 0, …, F 4 = 3, 5, 17, 257, 65537`, and
explicit witnesses `k = 5, 8, 22, 274, 65704` for
`n = 0, …, 4` respectively; each case is checked
by `interval_cases` and `norm_num`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat (agent
claude-code, model claude-opus-5-5, 2026-12-05,
upstream PR #178172, closed/merged), with
`proofs/oeis-a063897.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `b5e5eac8`).  Disclosure: the proof-file
existence check returned its first lines (the
import and theorem header) and the PR metadata
response included its short body (lease/agent/
model/problem link), which were seen; no proof
code was read beyond that header and no code was
copied.  This is our own proof, a verified local
proof, not a claim to a new upstream solution.
-/

namespace Musemath.OeisA063897

/-- Replicating `OMA.S_oeis_a063897.F` exactly:
the Fermat number `F_j = 2^(2^j) + 1`. -/
def F (j : ℕ) : ℕ := 2 ^ 2 ^ j + 1

theorem main : ∀ n : ℕ, n ≤ 4 →
    ∃ k : ℕ, ∀ j ≤ n, F j < k ∧ (k - F j).Prime := by
  intro n hn
  interval_cases n
  · exact ⟨5, by intro j hj; interval_cases j; norm_num [F]⟩
  · exact ⟨8, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨22, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨274, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨65704, by intro j hj; interval_cases j <;> norm_num [F]⟩

end Musemath.OeisA063897
