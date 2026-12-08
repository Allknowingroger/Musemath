import OMAReductions.R_oeis_a262526_R1
import Mathlib.Tactic.IntervalCases

-- Step oeis-a262526.R1.H1: hypothesis H1 of reduction oeis-a262526.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the problem
-- brief reporting this target already solved by @kent234535 via
-- lefttosolve2/open-math-agents PR #213640 (closed, merged
-- 2026-12-07), with proofs/oeis-a262526.R1.H1.lean present on
-- upstream main (existence checked by a HEAD request only);
-- PR #215116 and PR #215064 for this target are also open
-- (titles/state only). No upstream proof or pull request body
-- was read or copied; this is our own proof.
--
-- H1 := ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k,
-- where r k counts triples u ≤ v ≤ w of base-10 palindromes
-- with u + v + w = k, and aData lists the A262526 terms. The
-- other hypotheses of the reduction (H2: listed a ≤ 4 against
-- all k > 12; H3: listed a > 4 against all k > a) are not
-- proved here.
--
-- Proof: r is a Finset.filter card over (range (n+1))³, so the
-- values r 1, …, r 12 = 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 16
-- are closed by kernel `decide` (no `native_decide`, with
-- maxRecDepth raised for the n = 12 filter). They are strictly
-- increasing, so with a ∈ {1, 2, 3, 4} (a = 0 excluded by
-- membership in aData) and a < k ≤ 12 split by interval_cases,
-- every case follows by omega.

namespace OeisA262526H1

open OMA.S_oeis_a262526

set_option maxRecDepth 10000 in
/-- The values of `r` on `1, …, 12`, by kernel `decide`.
They are strictly increasing. -/
theorem r_values : r 1 = 1 ∧ r 2 = 2 ∧ r 3 = 3 ∧ r 4 = 4 ∧ r 5 = 5 ∧ r 6 = 7 ∧
    r 7 = 8 ∧ r 8 = 10 ∧ r 9 = 12 ∧ r 10 = 13 ∧ r 11 = 15 ∧ r 12 = 16 := by
  decide

/-- Hypothesis `H1` of reduction `oeis-a262526.R1`: listed
`a ≤ 4` beat every `a < k ≤ 12` under `r`. -/
theorem h1 : ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k := by
  intro a ha ha4 k hak hk12
  have ha1 : 1 ≤ a := by
    by_contra h
    interval_cases a
    simp [aData] at ha
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := r_values
  interval_cases a <;> interval_cases k <;> omega

end OeisA262526H1

theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 :=
  OeisA262526H1.h1
