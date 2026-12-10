import OMAReductions.R_oeis_a127441_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a127441.R1.H1: hypothesis H1 of
-- reduction oeis-a127441.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a127441.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a127441.R1`: the bridge from the integer
-- core to the statement as posed. If every
-- `n > 116` admits a prime `p > n` with
-- `(p - n) ^ 2 ≤ n`, then every `n > 116` admits
-- a prime `p > n` with `p ≤ n + √n` over the
-- reals. The integer core itself (`H2`) is not
-- proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a127441.R1.H1
-- Source sequence: https://oeis.org/A127441
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `H1` is the implication above and
-- `H2` is the integer core (statement `sorry`
-- count 1, only statement `main`; reductions
-- `sorry` count 0).
--
-- Proof: from `(p - n) ^ 2 ≤ n`, cast to the
-- reals and apply `Real.le_sqrt` to get
-- `p - n ≤ √n`; then split `p = n + (p - n)`
-- and add.
--
-- Duplicate status:
-- `proofs/oeis-a127441.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 706 chars,
-- `sorry` count 0); closed batch pull request
-- #176038 by @NOELOO6 includes this step, and
-- open exact-title pull requests #177600 and
-- #131251 also cover it (titles/state/authors
-- only, bodies filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports, doc headings and
-- `main`/`H1`/`H2` types only, with proof lines
-- suppressed. No upstream proof, pull request or
-- reduction proof body was read, and no code was
-- copied. This is our own proof, not a claim to
-- a new upstream solution.

namespace OeisA127441H1

theorem h1 : OMA.R_oeis_a127441_R1.H1 := by
  intro h n hn
  obtain ⟨p, hp, hpn, hle⟩ := h n hn
  refine ⟨p, hp, hpn, ?_⟩
  have hcast : ((p - n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hle
  have hsplit : (p : ℝ) = (n : ℝ) + ((p - n : ℕ) : ℝ) := by
    have hdecomp : p = n + (p - n) :=
      (Nat.add_sub_cancel' hpn.le).symm
    exact_mod_cast hdecomp
  rw [hsplit]
  linarith [hcast]

end OeisA127441H1

theorem OMA.solution : OMA.R_oeis_a127441_R1.H1 :=
  OeisA127441H1.h1
