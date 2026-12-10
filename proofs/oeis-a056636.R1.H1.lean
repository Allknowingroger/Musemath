import OMAReductions.R_oeis_a056636_R1
import Mathlib.Tactic.IntervalCases

-- Step oeis-a056636.R1.H1: hypothesis H1 of
-- reduction oeis-a056636.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a056636.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a056636.R1`: every listed term of OEIS
-- A056636 is even, i.e. for every index `i`
-- within the list `terms`,
-- `Even (terms.getD i 0)`. The sequence lists,
-- for `n = 0, ..., 45`, the conjecturally
-- largest even integer that is a sum of two
-- primes in at most `n` ways. The other
-- hypotheses (`H2`, that the number of ways
-- for each listed value is at most its index,
-- and `H3`, that every larger even number has
-- more ways) are not proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a056636.R1.H1
-- Source sequence: https://oeis.org/A056636
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `terms` is the upstream
-- definition used directly below, and `H1` is
-- `∀ i : ℕ, i < terms.length →
-- Even (terms.getD i 0)` (statement `sorry`
-- count 1, only statement `main`; reductions
-- `sorry` count 0).
--
-- Proof: `terms` has 46 entries; case-split on
-- the index and check each entry is even by
-- kernel `decide`.
--
-- Duplicate status:
-- `proofs/oeis-a056636.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 286 chars,
-- `sorry` count 0), and exact-title pull
-- request #221661 by @lastguru-net is closed
-- and merged (title/state/author only, body
-- filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports, doc comments and
-- `main`/`H1`/`H2`/`H3` types, including the
-- statement `sorry` line; the reduction proof
-- lines were suppressed and not read. No
-- upstream proof, pull request or reduction
-- proof body was read, and no code was copied.
-- This is our own proof, not a claim to a new
-- upstream solution.

namespace OeisA056636H1

open OMA.S_oeis_a056636 (terms)

theorem h1 : OMA.R_oeis_a056636_R1.H1 := by
  intro i hi
  have hi46 : i < 46 := hi
  interval_cases i <;> decide

end OeisA056636H1

theorem OMA.solution : OMA.R_oeis_a056636_R1.H1 :=
  OeisA056636H1.h1
