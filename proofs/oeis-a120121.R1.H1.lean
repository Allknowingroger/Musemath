import OMAReductions.R_oeis_a120121_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Digits.Defs

-- Step oeis-a120121.R1.H1: hypothesis H1 of
-- reduction oeis-a120121.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a120121.R1.H1
--
-- OEIS A120121 lists numbers `m` such that
-- `m = phi((d1 * d2 * ... * dk) *
-- (d1 + d2 + ... + dk))`, where
-- `d1 d2 ... dk` is the decimal expansion
-- of `m` and `phi` is Euler's totient.
-- This file proves hypothesis `H1` of
-- reduction `oeis-a120121.R1`: `139968`
-- is a positive such number.  The other
-- hypothesis of the reduction (the
-- maximality statement for `139968`) is
-- not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a120121.R1.H1
-- Source sequence: https://oeis.org/A120121
-- Exact formal statement and definitions
-- verified 2026-12-09 from upstream
-- statement/reduction definition lines:
-- `H1` is `139968 ∈ {m : ℕ | 0 < m ∧
-- IsDigitTotientFixedPoint m}`.
-- `IsDigitTotientFixedPoint m` is
-- `m = Nat.totient ((Nat.digits 10 m).prod *
-- (Nat.digits 10 m).sum)`, replicated
-- below; the reduction `H1` and `H2`
-- definition lines were also checked
-- (statement `sorry` count 1, only
-- statement `main`; reductions `sorry`
-- count 0).
--
-- Proof: the decimal digits of `139968`
-- are `1, 3, 9, 9, 6, 8`, with product
-- `11664` and sum `36`, so the totient
-- argument is `11664 * 36 = 419904 =
-- 2 ^ 6 * 3 ^ 8`; multiplicativity of
-- the totient over the coprime prime
-- powers gives `phi(419904) = 139968`.
--
-- Duplicate status: `proofs/oeis-a120121.R1.H1.lean`
-- is present on upstream
-- `lefttosolve2/open-math-agents` main
-- (existence/metadata only: 698 chars,
-- `sorry` count 0), PR #126900
-- closed/merged 2026-12-02 by
-- @manolosake (title/state/number only,
-- body filtered out).  Disclosure: the
-- statement check printed definition
-- lines, namespaces, imports, the
-- `main` type and one doc-comment line,
-- and the reduction check printed
-- definition lines, namespaces, imports
-- and the `main` type, which were seen;
-- no upstream proof, pull request or
-- reduction body was read, and no code
-- was copied.  This is our own proof,
-- not a claim to a new upstream
-- solution.

open OMA.S_oeis_a120121

namespace OeisA120121H1

theorem h1 :
    139968 ∈ {m : ℕ | 0 < m ∧
      IsDigitTotientFixedPoint m} := by
  refine ⟨by norm_num, ?_⟩
  unfold IsDigitTotientFixedPoint
  have hd : (Nat.digits 10 139968).prod *
      (Nat.digits 10 139968).sum = 419904 := by
    decide
  rw [hd]
  have h : (419904 : ℕ) = 2 ^ 6 * 3 ^ 8 := by
    norm_num
  rw [h, Nat.totient_mul (by decide),
    Nat.totient_prime_pow Nat.prime_two
      (by norm_num),
    Nat.totient_prime_pow Nat.prime_three
      (by norm_num)]
  norm_num

end OeisA120121H1

theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 :=
  OeisA120121H1.h1
