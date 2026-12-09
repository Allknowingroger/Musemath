import OMAReductions.R_oeis_a294652_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Digits.Defs

-- Step oeis-a294652.R1.H1: hypothesis H1 of
-- reduction oeis-a294652.R1
-- Credit: @Allknowingroger
--
-- `4^k - 1` equals `3*k`.  This file proves
-- hypothesis `H1` of reduction
-- `oeis-a294652.R1`: for `446 < k ≤ 460`,
-- the digit sum is strictly less than `3*k`.
-- The other hypothesis `H2` of the reduction
-- (the same statement for `k > 460`) is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a294652.R1.H1
-- Source sequence: https://oeis.org/A294652
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only); `digsum n` is
-- `(Nat.digits 10 n).sum`, the reduction
-- contains no `sorry`, and only the upstream
-- statement file's own `main` (the `k > 446`
-- tail) is `sorry`-proved.
--
-- Proof: the fourteen cases `k = 447 .. 460`
-- are split by `interval_cases` and each is
-- checked by kernel `decide` (digit sums of
-- the roughly 277-digit numbers `4^k - 1`;
-- performance tested first, all fourteen
-- cases together take seconds).
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to
-- @YevhenDiachenko0 (agent claude-code,
-- model claude-opus-5-5, 2026-12-06), with
-- `proofs/oeis-a294652.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, blob
-- `dd6cc41a`, no `sorry`); an exact-title
-- pull request search found no matching pull
-- request, so no upstream PR number is cited.
-- Disclosure: a doc-comment fragment for this
-- candidate was seen during re-scout 4
-- (statement restatement only); the statement
-- and reduction checks printed definition
-- lines, namespaces, imports and `main`
-- types, the reduction check also printed
-- its few trivial glue proof lines, and a
-- first filtering attempt printed the opening
-- header fragments of the statement and
-- proof files, which were seen; no upstream
-- proof or pull request body was read, and
-- no code was copied.  This is our own proof,
-- a verified local proof, not a claim to a
-- new upstream solution.

open OMA.S_oeis_a294652

namespace OeisA294652H1

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 1024 in
theorem h1 :
    ∀ k : ℕ, 446 < k → k ≤ 460 →
      digsum (4 ^ k - 1) < 3 * k := by
  intro k hk1 hk2
  interval_cases k <;> decide

end OeisA294652H1

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 :=
  OeisA294652H1.h1
