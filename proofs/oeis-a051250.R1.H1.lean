import OMAReductions.R_oeis_a051250_R1
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a051250.R1.H1: hypothesis H1 of
-- reduction oeis-a051250.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a051250.R1.H1
--
-- This file proves hypothesis `H1` of
-- reduction `oeis-a051250.R1`: `60` is a
-- term, where `IsTerm n` means `0 < n` and
-- every `k` with `1 < k < n` coprime to `n`
-- is a prime power.  The other hypothesis
-- of the reduction (`H2`, maximality of
-- `60`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a051250.R1.H1
-- Source sequence: https://oeis.org/A051250
-- Exact formal statement and definitions
-- verified 2026-12-09 from upstream
-- statement/reduction definition lines:
-- `H1` is `60 ∈ {n : ℕ | IsTerm n}` and
-- `IsTerm n` is `0 < n ∧ ∀ k : ℕ, 1 < k →
-- k < n → Nat.Coprime k n → IsPrimePow k`,
-- replicated below; the reduction `H1` and
-- `H2` definition lines were also checked
-- (statement `sorry` count 1, only
-- statement `main`; reductions `sorry`
-- count 0).
--
-- Proof: finite case check over
-- `1 < k < 60`.  In each case either `k`
-- is not coprime to `60`, or `k` is prime,
-- or `k = 49 = 7 ^ 2`.
--
-- Duplicate status: `proofs/oeis-a051250.R1.H1.lean`
-- is present on upstream
-- `lefttosolve2/open-math-agents` main
-- (existence/metadata only, blob
-- `ceb788cb`), PR #112256 closed
-- 2026-11-30 by @RiverMint78 and open
-- exact-title PR #114641 by
-- @j4c0bdodd-ship-it (title/state only,
-- body filtered out).  Disclosure: the
-- statement/reduction checks printed only
-- definition lines, namespaces, imports
-- and `main` types, which were seen; no
-- upstream proof, pull request or
-- reduction body was read, and no code
-- was copied.  This is our own proof,
-- not a claim to a new upstream
-- solution.

open OMA.S_oeis_a051250

namespace OeisA051250H1

theorem h1 : 60 ∈ {n : ℕ | IsTerm n} := by
  refine ⟨by norm_num, ?_⟩
  intro k hk1 hk60 hcop
  interval_cases k <;>
    solve
      | exact absurd hcop (by decide)
      | (apply Nat.Prime.isPrimePow; norm_num)
      | (rw [isPrimePow_nat_iff];
          exact ⟨7, 2, by norm_num, by norm_num,
            by norm_num⟩)

end OeisA051250H1

theorem OMA.solution : OMA.R_oeis_a051250_R1.H1 :=
  OeisA051250H1.h1
