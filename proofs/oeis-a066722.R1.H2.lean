import OMAReductions.R_oeis_a066722_R1

-- Step oeis-a066722.R1.H2: hypothesis H2 of reduction oeis-a066722.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the problem
-- brief reporting this target already solved by
-- @PhantasticUniverse via lefttosolve2/open-math-agents
-- PR #211768 (closed, merged 2026-12-06); PR #214240 and
-- PR #187378 for this target are also open (titles/state only,
-- bodies filtered out and not read). The reduction file also
-- contains an h2_true lemma; only the H1/H2 definitions and
-- the following set_option line were read, not its proof body.
-- No upstream proof or pull request body was read or copied;
-- this is our own proof.
--
-- H2 := ∀ n : ℕ, (n = 60 ∨ … ∨ n = 332) →
--   (goldbachReps n).card = 6, where goldbachReps n is the
-- finset of primes p ≤ n - p with n - p prime (the ways of
-- writing n as a sum of two primes, without order). The other
-- hypothesis of the reduction (H1: no number other than the
-- sixteen listed has exactly six representations, the open
-- core) is not proved here.
--
-- Proof: goldbachReps n is a Finset.filter over range (n + 1)
-- with decidable primality tests, so each of the sixteen
-- cases (largest n = 332) is closed by kernel decide (no
-- native_decide, with maxRecDepth raised for the filters).

namespace OeisA066722H2

open OMA.S_oeis_a066722

set_option maxRecDepth 1000000 in
/-- Hypothesis `H2` of reduction `oeis-a066722.R1`: each of
the sixteen listed numbers has exactly six Goldbach
representations. -/
theorem h2 : ∀ n : ℕ,
    (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
      n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332) →
    (goldbachReps n).card = 6 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

end OeisA066722H2

theorem OMA.solution : OMA.R_oeis_a066722_R1.H2 :=
  OeisA066722H2.h2
