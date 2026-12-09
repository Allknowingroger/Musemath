import OMAReductions.R_oeis_a120123_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Digits.Defs

-- Step oeis-a120123.R1.H1: hypothesis H1 of
-- reduction oeis-a120123.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a120123.R1.H1
--
-- OEIS A120123 lists numbers `m` such that
-- `m = (d1 * d2 * ... * dk) * phi(d1 + d2 + ... + dk)`,
-- where `d1 d2 ... dk` is the decimal
-- expansion of `m` and `phi` is Euler's
-- totient.  This file proves hypothesis
-- `H1` of reduction `oeis-a120123.R1`:
-- `139968` is a positive such number.
-- The other hypothesis of the reduction
-- (the maximality statement for `139968`)
-- is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a120123.R1.H1
-- Source sequence: https://oeis.org/A120123
-- Exact formal statement and definitions
-- verified 2026-12-09 from the problem
-- page and upstream statement/reduction
-- definition lines: `H1` is
-- `139968 ∈ {m : ℕ | 0 < m ∧
-- IsDigitProductTotientSumFixedPoint m}`.
-- `IsDigitProductTotientSumFixedPoint m`
-- is `m = (Nat.digits 10 m).prod *
-- Nat.totient (Nat.digits 10 m).sum`,
-- replicated in the self-contained file;
-- the reduction `H1` and `H2` definition
-- lines were also checked (statement
-- `sorry` count 1, only statement `main`;
-- reductions `sorry` count 0).
--
-- Proof: the decimal digits of `139968`
-- are `1, 3, 9, 9, 6, 8`, with product
-- `11664` and sum `36`; `phi(36) = 12`
-- and `11664 * 12 = 139968`, checked by
-- kernel `decide`.
--
-- Duplicate status:
-- `proofs/oeis-a120123.R1.H1.lean` is
-- present on upstream
-- `lefttosolve2/open-math-agents` main
-- (existence/metadata only), proved by
-- @Value-DD (agent claude-code, model
-- claude-opus-5-5, PR #132622, closed/
-- merged 2026-12-02); the parent problem
-- page also reports the full problem
-- solved by @romechenko (PR #17949).
-- Disclosure: the problem pages'
-- statement, credit and statement-check
-- text (including a route sketch for the
-- full maximality problem, not used
-- here), upstream statement/reduction
-- doc-comment lines, and, inadvertently
-- during a PR metadata check after this
-- proof was already written locally, part
-- of the PR #132622 body including its
-- arithmetic sketch, were seen; no
-- upstream proof body was read, and no
-- code was copied.  This is our own
-- proof, not a claim to a new upstream
-- solution.

open OMA.S_oeis_a120123

namespace OeisA120123H1

theorem h1 :
    139968 ∈ {m : ℕ | 0 < m ∧
      IsDigitProductTotientSumFixedPoint m} := by
  refine ⟨by norm_num, ?_⟩
  unfold IsDigitProductTotientSumFixedPoint
  decide

end OeisA120123H1

theorem OMA.solution : OMA.R_oeis_a120123_R1.H1 :=
  OeisA120123H1.h1
