import OMAReductions.R_oeis_a220419_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a220419.R1.H1: hypothesis H1 of
-- reduction oeis-a220419.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a220419.R1.H1
--
-- OEIS A220419 concerns representations
-- `n = x + y` with `2 * x + 1`, `2 * y - 1`
-- and `x ^ 3 + 2 * y ^ 3` all prime.  This
-- file proves hypothesis `H1` of reduction
-- `oeis-a220419.R1`: for every `n` with
-- `527 < n ≤ 557` there are positive `x, y`
-- with `x + y = n` and those three numbers
-- prime.  The other hypothesis `H2` of the
-- reduction (the corresponding statement
-- for `557 < n`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a220419.R1.H1
-- Source sequence: https://oeis.org/A220419
-- Exact formal statement verified 2026-12-09
-- from the upstream statement and reduction
-- definitions (definition lines only; the
-- problem page fetch timed out): `H1` is
-- `∀ n : ℕ, 527 < n → n ≤ 557 →
-- ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
-- Nat.Prime (2 * x + 1) ∧
-- Nat.Prime (2 * y - 1) ∧
-- Nat.Prime (x ^ 3 + 2 * y ^ 3)`, with no
-- custom definition; the reduction contains
-- no `sorry`, and only the upstream statement
-- file's own `main` (the unbounded statement)
-- is `sorry`-proved.
--
-- Proof: explicit witnesses `x` for
-- `n = 528, …, 557` (with `y = n - x`),
-- found by direct search, are checked by
-- `interval_cases` and `norm_num`
-- primality certificates (the largest cubic
-- prime occurring is `291072413`, at
-- `n = 547`).
--
-- Duplicate status: checking before proof
-- work found `proofs/oeis-a220419.R1.H1.lean`
-- already present on upstream
-- `lefttosolve2/open-math-agents` main
-- (existence/metadata only), so this step
-- was already proved upstream; an
-- exact-title pull request search found no
-- matching title.  Disclosure: the statement
-- and reduction checks printed only
-- definition lines, namespaces, imports and
-- the `main` type, the proof existence check
-- printed only length and `sorry`-count
-- metadata, and a broader search returned
-- unrelated issue titles only, which were
-- seen; no upstream proof or pull request
-- body was read, and no code was copied.
-- This is our own proof, a verified local
-- proof, not a claim to a new upstream
-- solution.


namespace OeisA220419H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem h1 :
    ∀ n : ℕ, 527 < n → n ≤ 557 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
        Nat.Prime (2 * x + 1) ∧ Nat.Prime (2 * y - 1) ∧
        Nat.Prime (x ^ 3 + 2 * y ^ 3) := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨299, 229, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨309, 220, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨299, 231, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 100, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨261, 271, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 252, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨455, 79, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨261, 274, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨341, 195, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨371, 166, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨309, 229, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 300, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨329, 211, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨231, 310, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨221, 321, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨323, 220, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨375, 169, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨371, 174, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨341, 205, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 526, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨323, 225, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 190, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨261, 289, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 300, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 301, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨363, 190, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨323, 231, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨371, 184, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨345, 211, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 66, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

end OeisA220419H1

theorem OMA.solution : OMA.R_oeis_a220419_R1.H1 :=
  OeisA220419H1.h1
