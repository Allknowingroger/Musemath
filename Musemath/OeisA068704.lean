import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Left to Solve step oeis-a068704.R1.H1

OEIS A068704: `a(n)` is the smallest prime obtained
as the concatenation of `n^k, n^(k-1), …, n^2, n, 1`
for some `k ≥ 1`, or `0` if no such prime exists.
This file proves hypothesis `H1` of reduction
`oeis-a068704.R1`: for every `1 ≤ n ≤ 10` there is
some `k ≥ 1` with `powerConcat n k` prime, where
`powerConcat n k` is that concatenation.  Hypothesis
`H2`, covering every `n > 10`, is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a068704.R1.H1
Source sequence: https://oeis.org/A068704
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`concat10 a b := a * 10 ^ (Nat.digits 10 b).length + b`
and `powerConcat n 0 := 1`,
`powerConcat n (k+1) := concat10 (n ^ (k+1)) (powerConcat n k)`
in `statements/oeis-a068704.lean` (blob `bcd7c30c`),
and `H1` is
`∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k)`
in `reductions/oeis-a068704.R1.lean`
(blob `987061c0`, no `sorry` in the reduction;
both definitions are computable and do not depend
on any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: `interval_cases` reduces to `n = 1, …, 10`,
and each case is closed by an explicit witness
`k` (`k = 1` for `n = 1, 3, 4, 6, 7, 10`, giving
`11, 31, 41, 61, 71, 101`; `k = 2` for
`n = 2, 5, 8, 9`, giving `421, 2551, 6481, 8191`)
with primality checked by `norm_num`
(no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @PhantasticUniverse (agent antigravity,
model Gemini 4 Neon, 2026-12-06, upstream
PR #211801, closed/merged), with
`proofs/oeis-a068704.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `7bf74f03`, metadata only), and open
upstream PRs #207919 and #137757 with the same
title (title/state only).  No upstream proof or
pull request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.
-/

namespace Musemath.OeisA068704

/-- Decimal concatenation, replicating
`OMA.S_oeis_a068704.concat10` exactly. -/
def concat10 (a b : ℕ) : ℕ :=
  a * 10 ^ (Nat.digits 10 b).length + b

/-- Concatenation of `n^k, n^(k-1), …, n, 1`,
replicating `OMA.S_oeis_a068704.powerConcat`
exactly. -/
def powerConcat (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => concat10 (n ^ (k + 1)) (powerConcat n k)

/-- Hypothesis `H1` of reduction `oeis-a068704.R1`:
for `1 ≤ n ≤ 10`, some `k ≥ 1` makes the
concatenation `powerConcat n k` prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k) := by
  intro n hn1 hn10
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, by norm_num, by norm_num [powerConcat, concat10]⟩

end Musemath.OeisA068704
