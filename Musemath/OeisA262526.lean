import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod

/-!
# Left to Solve step oeis-a262526.R1.H1

OEIS A262526 lists the positions of the latest occurrences of
the increasing minima of `r`, where `r k` counts the triples
`u ≤ v ≤ w` of base-10 palindromes (including `0`) with
`u + v + w = k`; it is conjectured that every `k` greater
than a listed term `a` has `r k > r a`. This file proves
hypothesis `H1` of reduction `oeis-a262526.R1`: for listed
`a ≤ 4` (that is, `a ∈ {1, 2, 3, 4}`) and `a < k ≤ 12`,
`r a < r k`. The other hypotheses of the reduction — `H2`
(the same listed `a ≤ 4` against all `k > 12`) and `H3`
(listed `a > 4` against all `k > a`) — are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a262526.R1.H1
Source sequence: https://oeis.org/A262526
Exact formal statement verified 2026-12-08 from
`statements/oeis-a262526.lean` (blob
`9e1ffa36f8dd6f2af60c16a15b999475c7b6d4fe`) and
`reductions/oeis-a262526.R1.lean` (blob
`51de02cb38c241a320ddb5712ba7c641816bfe98`, only the
`H1`/`H2`/`H3` definitions read) in
`lefttosolve2/open-math-agents`, where
`H1 := ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k`.
The definitions `IsPal`, `r` and `aData` below replicate the
upstream computable definitions exactly; they do not depend
on `sorry` (only the statement file's `main` is
`sorry`-proved upstream, and the reduction file contains no
`sorry`).

Computation: `r` is a `Finset.filter` card over
`(range (n+1))³`, so each value `r n` for `n ≤ 12` is closed
by kernel `decide` (no `native_decide`), with
`maxRecDepth` raised for the `n = 12` filter. The values are
`r 1, …, r 12 = 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 16`,
strictly increasing, so every case `a < k` follows by
`omega` once `a ∈ {1, 2, 3, 4}` and `k ≤ 12` are split by
`interval_cases` (`a = 0` is excluded by membership in
`aData`).

Status note (2026-12-08): duplicate-disclosed. Checking
before proof work found the problem brief reporting this
target already solved by @kent234535 via
`lefttosolve2/open-math-agents` PR #213640 (closed, merged
2026-12-07), and `proofs/oeis-a262526.R1.H1.lean` is present
on upstream main (existence checked by a HEAD request only).
Two further pull requests for this target, PR #215116 and
PR #215064, are open (titles/state only). No upstream proof
or pull request body was read or copied; this is our own
proof, a verified local proof, not a claim to a new
upstream solution.
-/

namespace Musemath.OeisA262526

/-- `m` is a base-10 palindrome (A002113, including `0`).
Replicated exactly from the upstream statement file. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

instance : DecidablePred IsPal := fun m => inferInstanceAs (Decidable (_ = _))

/-- A261132(n): the number of triples `u ≤ v ≤ w` of base-10
palindromes with `u + v + w = n`. Replicated exactly from
the upstream statement file. -/
def r (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsPal t.1 ∧ IsPal t.2.1 ∧ IsPal t.2.2).card

/-- The listed terms `a(1), ..., a(37)` of A262526.
Replicated exactly from the upstream statement file. -/
def aData : List ℕ :=
  [1, 2, 3, 4, 98, 120, 142, 164, 172, 192, 212, 223, 2082, 2102, 2203, 2213, 130282, 130992,
    131392, 131492, 131592, 131742, 131752, 131792, 131902, 132002, 132102, 132192, 132202,
    132482, 132502, 132602, 132662, 132672, 132752, 132782, 132802]

set_option maxRecDepth 10000 in
/-- The values of `r` on `1, …, 12`, by kernel `decide`.
They are strictly increasing. -/
theorem r_values : r 1 = 1 ∧ r 2 = 2 ∧ r 3 = 3 ∧ r 4 = 4 ∧ r 5 = 5 ∧ r 6 = 7 ∧
    r 7 = 8 ∧ r 8 = 10 ∧ r 9 = 12 ∧ r 10 = 13 ∧ r 11 = 15 ∧ r 12 = 16 := by
  decide

/-- Hypothesis `H1` of reduction `oeis-a262526.R1`: listed
`a ≤ 4` beat every `a < k ≤ 12` under `r`. -/
theorem main : ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k := by
  intro a ha ha4 k hak hk12
  have ha1 : 1 ≤ a := by
    by_contra h
    interval_cases a
    simp [aData] at ha
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := r_values
  interval_cases a <;> interval_cases k <;> omega

end Musemath.OeisA262526

#print axioms Musemath.OeisA262526.main
