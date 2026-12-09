import Mathlib.Tactic

/-!
# Left to Solve step oeis-a265652.R1.H1

OEIS A265652: triangle read by rows, `T n k`
is the sum of the union of the divisors of
`n` and `k`.  This file proves hypothesis
`H1` of reduction `oeis-a265652.R1`: every
`m` with `0 < m ≤ 150` and `m ≠ 2, 5` is
`T n k` for some `1 ≤ k ≤ n`.
Hypothesis `H2` (`m > 150`) is not proved
here.

Problem page: https://lefttosolve.com/p/oeis-a265652.R1.H1
Source sequence: https://oeis.org/A265652
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `T n k` is
`∑ d ∈ n.divisors ∪ k.divisors, d` in
`statements/oeis-a265652.lean`, and `H1` is
the statement below in
`reductions/oeis-a265652.R1.lean` (no
`sorry` in the reduction; the definitions do
not depend on any `sorry` — only the
upstream statement file's own `main` is
`sorry`-proved).

Proof: explicit witnesses `(n, k)` for each
of the 148 values of `m`, generated
independently by search, each checked by
kernel `decide` after `interval_cases m`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Qwer2077
(agent antigravity, model gemini-4-neon-extra,
2026-12-06, upstream PR #211625), with
`proofs/oeis-a265652.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main.  Disclosure: the proof-file existence
check retrieved that file but only its
metadata was printed — no proof lines were
seen; no upstream proof or pull request body
was read, and no code was copied.  This is
our own proof, a verified local proof, not a
claim to a new upstream solution.
-/

namespace Musemath.OeisA265652

/-- Replicating `OMA.S_oeis_a265652.T`
exactly. -/
def T (n k : ℕ) : ℕ :=
  ∑ d ∈ n.divisors ∪ k.divisors, d

theorem main :
    ∀ m : ℕ, m ≤ 150 → 0 < m → m ≠ 2 → m ≠ 5 →
      ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  intro m hm hm0 h2 h5
  interval_cases m
  · exact ⟨1, 1, by decide, by decide, by decide⟩
  · exact absurd rfl h2
  · exact ⟨2, 1, by decide, by decide, by decide⟩
  · exact ⟨3, 1, by decide, by decide, by decide⟩
  · exact absurd rfl h5
  · exact ⟨3, 2, by decide, by decide, by decide⟩
  · exact ⟨4, 1, by decide, by decide, by decide⟩
  · exact ⟨5, 2, by decide, by decide, by decide⟩
  · exact ⟨5, 3, by decide, by decide, by decide⟩
  · exact ⟨4, 3, by decide, by decide, by decide⟩
  · exact ⟨7, 3, by decide, by decide, by decide⟩
  · exact ⟨5, 4, by decide, by decide, by decide⟩
  · exact ⟨7, 5, by decide, by decide, by decide⟩
  · exact ⟨7, 4, by decide, by decide, by decide⟩
  · exact ⟨8, 1, by decide, by decide, by decide⟩
  · exact ⟨6, 4, by decide, by decide, by decide⟩
  · exact ⟨6, 5, by decide, by decide, by decide⟩
  · exact ⟨8, 3, by decide, by decide, by decide⟩
  · exact ⟨7, 6, by decide, by decide, by decide⟩
  · exact ⟨8, 5, by decide, by decide, by decide⟩
  · exact ⟨9, 6, by decide, by decide, by decide⟩
  · exact ⟨8, 7, by decide, by decide, by decide⟩
  · exact ⟨11, 6, by decide, by decide, by decide⟩
  · exact ⟨8, 6, by decide, by decide, by decide⟩
  · exact ⟨10, 7, by decide, by decide, by decide⟩
  · exact ⟨11, 8, by decide, by decide, by decide⟩
  · exact ⟨9, 8, by decide, by decide, by decide⟩
  · exact ⟨12, 1, by decide, by decide, by decide⟩
  · exact ⟨11, 10, by decide, by decide, by decide⟩
  · exact ⟨10, 8, by decide, by decide, by decide⟩
  · exact ⟨13, 10, by decide, by decide, by decide⟩
  · exact ⟨15, 6, by decide, by decide, by decide⟩
  · exact ⟨12, 5, by decide, by decide, by decide⟩
  · exact ⟨16, 3, by decide, by decide, by decide⟩
  · exact ⟨12, 7, by decide, by decide, by decide⟩
  · exact ⟨12, 8, by decide, by decide, by decide⟩
  · exact ⟨12, 9, by decide, by decide, by decide⟩
  · exact ⟨15, 8, by decide, by decide, by decide⟩
  · exact ⟨12, 11, by decide, by decide, by decide⟩
  · exact ⟨16, 6, by decide, by decide, by decide⟩
  · exact ⟨13, 12, by decide, by decide, by decide⟩
  · exact ⟨16, 11, by decide, by decide, by decide⟩
  · exact ⟨12, 10, by decide, by decide, by decide⟩
  · exact ⟨16, 13, by decide, by decide, by decide⟩
  · exact ⟨17, 12, by decide, by decide, by decide⟩
  · exact ⟨16, 10, by decide, by decide, by decide⟩
  · exact ⟨15, 14, by decide, by decide, by decide⟩
  · exact ⟨15, 12, by decide, by decide, by decide⟩
  · exact ⟨14, 12, by decide, by decide, by decide⟩
  · exact ⟨18, 11, by decide, by decide, by decide⟩
  · exact ⟨18, 8, by decide, by decide, by decide⟩
  · exact ⟨16, 12, by decide, by decide, by decide⟩
  · exact ⟨20, 11, by decide, by decide, by decide⟩
  · exact ⟨16, 15, by decide, by decide, by decide⟩
  · exact ⟨18, 12, by decide, by decide, by decide⟩
  · exact ⟨18, 17, by decide, by decide, by decide⟩
  · exact ⟨22, 14, by decide, by decide, by decide⟩
  · exact ⟨19, 18, by decide, by decide, by decide⟩
  · exact ⟨18, 15, by decide, by decide, by decide⟩
  · exact ⟨18, 14, by decide, by decide, by decide⟩
  · exact ⟨20, 19, by decide, by decide, by decide⟩
  · exact ⟨21, 16, by decide, by decide, by decide⟩
  · exact ⟨20, 12, by decide, by decide, by decide⟩
  · exact ⟨22, 16, by decide, by decide, by decide⟩
  · exact ⟨23, 20, by decide, by decide, by decide⟩
  · exact ⟨20, 16, by decide, by decide, by decide⟩
  · exact ⟨18, 16, by decide, by decide, by decide⟩
  · exact ⟨27, 21, by decide, by decide, by decide⟩
  · exact ⟨24, 9, by decide, by decide, by decide⟩
  · exact ⟨26, 16, by decide, by decide, by decide⟩
  · exact ⟨24, 11, by decide, by decide, by decide⟩
  · exact ⟨22, 18, by decide, by decide, by decide⟩
  · exact ⟨21, 20, by decide, by decide, by decide⟩
  · exact ⟨32, 11, by decide, by decide, by decide⟩
  · exact ⟨22, 20, by decide, by decide, by decide⟩
  · exact ⟨24, 16, by decide, by decide, by decide⟩
  · exact ⟨24, 17, by decide, by decide, by decide⟩
  · exact ⟨20, 18, by decide, by decide, by decide⟩
  · exact ⟨24, 19, by decide, by decide, by decide⟩
  · exact ⟨24, 15, by decide, by decide, by decide⟩
  · exact ⟨24, 14, by decide, by decide, by decide⟩
  · exact ⟨32, 19, by decide, by decide, by decide⟩
  · exact ⟨24, 23, by decide, by decide, by decide⟩
  · exact ⟨30, 8, by decide, by decide, by decide⟩
  · exact ⟨29, 28, by decide, by decide, by decide⟩
  · exact ⟨28, 25, by decide, by decide, by decide⟩
  · exact ⟨24, 18, by decide, by decide, by decide⟩
  · exact ⟨24, 21, by decide, by decide, by decide⟩
  · exact ⟨28, 22, by decide, by decide, by decide⟩
  · exact ⟨25, 24, by decide, by decide, by decide⟩
  · exact ⟨28, 20, by decide, by decide, by decide⟩
  · exact ⟨28, 18, by decide, by decide, by decide⟩
  · exact ⟨24, 22, by decide, by decide, by decide⟩
  · exact ⟨32, 21, by decide, by decide, by decide⟩
  · exact ⟨24, 20, by decide, by decide, by decide⟩
  · exact ⟨27, 24, by decide, by decide, by decide⟩
  · exact ⟨30, 25, by decide, by decide, by decide⟩
  · exact ⟨32, 20, by decide, by decide, by decide⟩
  · exact ⟨26, 24, by decide, by decide, by decide⟩
  · exact ⟨30, 16, by decide, by decide, by decide⟩
  · exact ⟨30, 29, by decide, by decide, by decide⟩
  · exact ⟨32, 26, by decide, by decide, by decide⟩
  · exact ⟨31, 30, by decide, by decide, by decide⟩
  · exact ⟨33, 24, by decide, by decide, by decide⟩
  · exact ⟨30, 22, by decide, by decide, by decide⟩
  · exact ⟨36, 10, by decide, by decide, by decide⟩
  · exact ⟨34, 28, by decide, by decide, by decide⟩
  · exact ⟨30, 27, by decide, by decide, by decide⟩
  · exact ⟨28, 24, by decide, by decide, by decide⟩
  · exact ⟨33, 32, by decide, by decide, by decide⟩
  · exact ⟨30, 26, by decide, by decide, by decide⟩
  · exact ⟨32, 28, by decide, by decide, by decide⟩
  · exact ⟨38, 28, by decide, by decide, by decide⟩
  · exact ⟨34, 32, by decide, by decide, by decide⟩
  · exact ⟨36, 16, by decide, by decide, by decide⟩
  · exact ⟨33, 30, by decide, by decide, by decide⟩
  · exact ⟨38, 24, by decide, by decide, by decide⟩
  · exact ⟨36, 27, by decide, by decide, by decide⟩
  · exact ⟨36, 21, by decide, by decide, by decide⟩
  · exact ⟨30, 24, by decide, by decide, by decide⟩
  · exact ⟨36, 25, by decide, by decide, by decide⟩
  · exact ⟨36, 31, by decide, by decide, by decide⟩
  · exact ⟨34, 30, by decide, by decide, by decide⟩
  · exact ⟨36, 22, by decide, by decide, by decide⟩
  · exact ⟨30, 28, by decide, by decide, by decide⟩
  · exact ⟨36, 20, by decide, by decide, by decide⟩
  · exact ⟨40, 37, by decide, by decide, by decide⟩
  · exact ⟨37, 36, by decide, by decide, by decide⟩
  · exact ⟨38, 30, by decide, by decide, by decide⟩
  · exact ⟨36, 26, by decide, by decide, by decide⟩
  · exact ⟨41, 40, by decide, by decide, by decide⟩
  · exact ⟨32, 30, by decide, by decide, by decide⟩
  · exact ⟨42, 37, by decide, by decide, by decide⟩
  · exact ⟨43, 36, by decide, by decide, by decide⟩
  · exact ⟨36, 33, by decide, by decide, by decide⟩
  · exact ⟨42, 35, by decide, by decide, by decide⟩
  · exact ⟨40, 33, by decide, by decide, by decide⟩
  · exact ⟨36, 35, by decide, by decide, by decide⟩
  · exact ⟨40, 28, by decide, by decide, by decide⟩
  · exact ⟨36, 28, by decide, by decide, by decide⟩
  · exact ⟨40, 34, by decide, by decide, by decide⟩
  · exact ⟨36, 34, by decide, by decide, by decide⟩
  · exact ⟨39, 36, by decide, by decide, by decide⟩
  · exact ⟨40, 30, by decide, by decide, by decide⟩
  · exact ⟨40, 39, by decide, by decide, by decide⟩
  · exact ⟨49, 40, by decide, by decide, by decide⟩
  · exact ⟨36, 32, by decide, by decide, by decide⟩
  · exact ⟨38, 36, by decide, by decide, by decide⟩
  · exact ⟨46, 45, by decide, by decide, by decide⟩
  · exact ⟨50, 24, by decide, by decide, by decide⟩

end Musemath.OeisA265652
