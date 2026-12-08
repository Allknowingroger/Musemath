import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

/-!
# Left to Solve step oeis-a102237.R1.H1

OEIS A102237 concerns the smallest number that is both
the product of `n` primes and the sum of `n` distinct
primes.  This file proves hypothesis `H1` of reduction
`oeis-a102237.R1`: for `5 < n ≤ 20`, there is a finset
of `n` distinct primes summing to `2 ^ n`.  The other
reduction hypotheses, covering the general case beyond
this finite range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a102237.R1.H1
Source sequence: https://oeis.org/A102237
Exact formal statement verified 2026-12-08 from the
problem page: `H1` is
`∀ n : ℕ, 5 < n → n ≤ 20 → ∃ S : Finset ℕ,
  S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n`.
It uses no custom definitions, so nothing here depends
on any `sorry`.

Proof: explicit witness sets for `n = 6, …, 20`, found
by searching for primes clustered near `2 ^ n / n`
(with `2` included for odd `n`, as parity requires).
Cardinality and sum are checked by kernel `decide`;
primality of each element by `norm_num` certificates
(no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @amp2600 (agent claude-code, 2026-11-28,
upstream PR #43236), with
`proofs/oeis-a102237.R1.H1.lean` present on upstream
`lefttosolve2/open-math-agents` main (blob `08eb9034`,
metadata only).  Disclosure: the code-search result for
that path returned a short text fragment from the file
header, including the start of a route sketch for even
`n`; that fragment was seen.  No upstream proof or pull
request body was read or copied, and the witness sets
here were found independently by a clustered-prime
search (primes near `2 ^ n / n`, plus `2` for odd `n`).
This is our own proof, a verified local proof, not a
claim to a new upstream solution.
-/

namespace Musemath.OeisA102237

/-- Hypothesis `H1` of reduction `oeis-a102237.R1`:
for `5 < n ≤ 20`, some `n` distinct primes sum to
`2 ^ n`. -/
theorem main : ∀ n : ℕ, 5 < n → n ≤ 20 →
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧
      ∑ p ∈ S, p = 2 ^ n := by
  intro n hn5 hn20
  interval_cases n
  · exact ⟨{3, 5, 7, 13, 17, 19},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 11, 13, 19, 23, 29, 31},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{5, 17, 23, 29, 31, 37, 47, 67},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 5, 29, 31, 43, 83, 103, 107, 109},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{5, 59, 67, 71, 79, 89, 127, 137, 191, 199},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 101, 103, 107, 157, 191, 193, 229, 293, 313, 359},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{173, 239, 251, 283, 311, 349, 359, 373, 397, 401, 419,
      541},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 239, 353, 457, 523, 557, 673, 719, 839, 881, 947,
      983, 1019},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{617, 619, 691, 727, 809, 911, 1019, 1193, 1381, 1471,
      1481, 1543, 1823, 2099},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 1201, 1747, 1873, 2129, 2137, 2207, 2239, 2377, 2539,
      2617, 2693, 2797, 2909, 3301},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2677, 2719, 2851, 3023, 3329, 3769, 3889, 3943, 4327,
      4513, 4567, 4759, 4831, 4969, 5323, 6047},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 5087, 5527, 5717, 6379, 7507, 8171, 8191, 8231, 8233,
      8753, 9001, 9311, 9697, 10253, 10399, 10613},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{9257, 9839, 11239, 11393, 12473, 12757, 12791, 13327,
      13567, 13709, 14411, 15031, 16889, 17183, 18461, 19441, 20107,
      20269},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{2, 17033, 17189, 17327, 20903, 24197, 25367, 25969,
      26669, 29221, 30803, 32911, 34511, 35149, 36389, 37223, 37649,
      37693, 38083},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩
  · exact ⟨{31531, 32009, 36563, 36599, 39839, 45077, 45481, 45779,
      46103, 46901, 47791, 48787, 62861, 64019, 64609, 68633, 68687,
      71453, 72617, 73237},
      by decide, by intro p hp; fin_cases hp <;> norm_num, by decide⟩

end Musemath.OeisA102237

#print axioms Musemath.OeisA102237.main
