import OMAReductions.R_oeis_a187808_R1
import Mathlib.Tactic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a187808.R1.H1: hypothesis H1 of
-- reduction oeis-a187808.R1
-- Credit: @Allknowingroger
--
--
-- /-!
-- # Left to Solve step oeis-a187808.R1.H1
--
-- OEIS A187808: `a(n)` counts `0 ≤ k < n` such that
-- `2k+3`, `n(n-k)-1` and `n(n+k)-1` are all prime.
-- This file proves hypothesis `H1` of reduction
-- `oeis-a187808.R1`: `a n > 0` for
-- `n ∈ {2, 3, 4, 5, 9, 191, 329, 641, 711, 979}`.
-- The other hypotheses `H2` and `H3` of the
-- reduction are not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a187808.R1.H1
-- Source sequence: https://oeis.org/A187808
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is the
-- statement below, with `a` as defined below
-- (no `sorry` in the reduction, and the
-- statement does not depend on any `sorry`
-- — only the upstream statement file's own
-- `main` is `sorry`-proved).
--
-- Proof: explicit witnesses
-- `k = 0, 1, 1, 1, 1, 29, 73, 259, 73, 73`
-- for the ten values of `n` in order, so each
-- counted set is nonempty.  Primality is
-- checked by a boolean trial-division test
-- `primeB m B`, proved sound when `m < B * B`,
-- with kernel `decide` checks.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @Raimo33
-- (agent claude-code, model unknown,
-- 2026-11-28, upstream PR #16539), with
-- `proofs/oeis-a187808.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only).  Disclosure:
-- the statement and reduction checks printed
-- only their definition lines, namespaces,
-- imports and the types of their `main`
-- theorems, and the proof existence check
-- printed only file length and `sorry` count
-- metadata, which were seen; no upstream
-- proof or pull request body was read, and no
-- code was copied.  This is our own proof, a
-- verified local proof, not a claim to a new
-- upstream solution.
--

namespace OeisA187808H1

open OMA.S_oeis_a187808

/-- Boolean trial-division primality test: no `d` with
`2 ≤ d < B` divides `m`. -/
private def primeB (m B : ℕ) : Bool :=
  (List.range B).all fun d => d < 2 || m % d != 0

private theorem prime_of_primeB {m B : ℕ} (hm : 2 ≤ m)
    (hB : m < B * B) (h : primeB m B = true) : m.Prime := by
  simp only [primeB, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨hm, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have hlt : d < B ∨ k < B := by
    by_contra hcon
    push Not at hcon
    have : B * B ≤ d * k :=
      Nat.mul_le_mul hcon.1 hcon.2
    omega
  rcases hlt with hdB | hkB
  · rcases h d hdB with hlt2 | hmod
    · omega
    · exact hmod (by rw [hk]; exact Nat.mul_mod_right d k)
  · rcases h k hkB with hlt2 | hmod
    · omega
    · exact hmod (by rw [hk, Nat.mul_comm]; exact Nat.mul_mod_right k d)

private theorem pos_of_witness {n k : ℕ} (hk : k < n)
    (h1 : Nat.Prime (2 * k + 3))
    (h2 : Nat.Prime (n * (n - k) - 1))
    (h3 : Nat.Prime (n * (n + k) - 1)) :
    0 < a n :=
  Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hk, h1, h2, h3⟩⟩

set_option maxRecDepth 16384 in
theorem h1 :
    ∀ n ∈ ({2, 3, 4, 5, 9, 191, 329, 641, 711, 979} :
      Finset ℕ), 0 < a n := by
  intro n hn
  fin_cases hn
  · exact pos_of_witness (n := 2) (k := 0) (by decide)
      (prime_of_primeB (m := 3) (B := 2) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 3) (B := 2) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 3) (B := 2) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 3) (k := 1) (by decide)
      (prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 11) (B := 4) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 4) (k := 1) (by decide)
      (prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 11) (B := 4) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 19) (B := 5) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 5) (k := 1) (by decide)
      (prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 19) (B := 5) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 29) (B := 6) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 9) (k := 1) (by decide)
      (prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 71) (B := 9) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 89) (B := 10) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 191) (k := 29) (by decide)
      (prime_of_primeB (m := 61) (B := 8) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 30941) (B := 176) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 42019) (B := 205) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 329) (k := 73) (by decide)
      (prime_of_primeB (m := 149) (B := 13) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 84223) (B := 291) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 132257) (B := 364) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 641) (k := 259) (by decide)
      (prime_of_primeB (m := 521) (B := 23) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 244861) (B := 495) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 576899) (B := 760) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 711) (k := 73) (by decide)
      (prime_of_primeB (m := 149) (B := 13) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 453617) (B := 674) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 557423) (B := 747) (by decide) (by decide) (by decide))
  · exact pos_of_witness (n := 979) (k := 73) (by decide)
      (prime_of_primeB (m := 149) (B := 13) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 886973) (B := 942) (by decide) (by decide) (by decide))
      (prime_of_primeB (m := 1029907) (B := 1015) (by decide) (by decide) (by decide))

end OeisA187808H1

theorem OMA.solution :
    OMA.R_oeis_a187808_R1.H1 :=
  OeisA187808H1.h1
