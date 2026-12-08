import OMAReductions.R_oeis_a133411_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice.Nat

-- Step oeis-a133411.R1.H1: hypothesis H1 of reduction oeis-a133411.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem brief reporting this target already solved by
-- @zhoubobby via lefttosolve2/open-math-agents PR #162925
-- (closed, merged 2026-12-04), and
-- proofs/oeis-a133411.R1.H1.lean is on upstream main
-- (metadata-only code search). Exact-title pull requests
-- #219615, #162931 and #109705 are also closed, and batch
-- PR #188761 is open (titles/state only). Disclosure: an
-- exact-title PR search returned pull request bodies,
-- including the body of #219615, which described this step
-- as holding by reflexivity from the base clauses
-- `a 1 = 1` and `b 1 = 1`; that description was seen. No
-- upstream proof code was read or copied; the proof below
-- is the base-clause computation itself. This is our own
-- proof, not a claim to a new upstream solution.
--
-- H1 is `b 1 = a 1`, where `a` is OEIS A133411 (least
-- highly composite proper multiple of the previous term)
-- and `b` is OEIS A019505 (smallest number with the same
-- number of divisors as twice the previous term), both
-- with offset 1 and index 0 a junk value. Both are
-- noncomputable pattern-matching definitions whose index
-- `n + 2` clauses use `sInf`; index `1` is `1` by an
-- explicit base clause in each, so H1 needs no
-- characterisation of the `sInf` terms. The other
-- hypotheses of the reduction are not proved here.

namespace OeisA133411H1

/-- Highly composite number: positive, with strictly more
divisors than every smaller positive integer. -/
def IsHC (m : ℕ) : Prop :=
  0 < m ∧ ∀ j, 0 < j → j < m → (Nat.divisors j).card < (Nat.divisors m).card

/-- A133411 with offset 1 (index 0 is junk). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | IsHC m ∧ a (n + 1) ∣ m ∧ a (n + 1) < m}

/-- A019505 with offset 1 (index 0 is junk). -/
noncomputable def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => sInf {m : ℕ | 0 < m ∧ (Nat.divisors m).card = (Nat.divisors (2 * b (n + 1))).card}

theorem a_one : a 1 = 1 := rfl

theorem b_one : b 1 = 1 := rfl

theorem h1 : b 1 = a 1 := by
  rw [b_one, a_one]

end OeisA133411H1

theorem OMA.solution : OMA.R_oeis_a133411_R1.H1 :=
  OeisA133411H1.h1
