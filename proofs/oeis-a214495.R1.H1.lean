import OMAReductions.R_oeis_a214495_R1
import Mathlib.Tactic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a214495.R1.H1: hypothesis H1 of
-- reduction oeis-a214495.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a214495.R1.H1
--
-- OEIS A214495: the smallest `k > 0` such that
-- `(3 ^ n - k) * 3 ^ n - 1` and
-- `(3 ^ n - k) * 3 ^ n + 1` are a twin prime
-- pair.  This file proves hypothesis `H1` of
-- reduction `oeis-a214495.R1`: such a `k`
-- exists for every `0 < n ≤ 8`.  The other
-- hypothesis `H2` of the reduction is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a214495.R1.H1
-- Source sequence: https://oeis.org/A214495
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is the
-- statement below, with no custom definition
-- (no `sorry` in the reduction, and the
-- statement does not depend on any `sorry`
-- — only the upstream statement file's own
-- `main` is `sorry`-proved).
--
-- Proof: explicit witnesses
-- `k = 1, 1, 11, 19, 7, 1, 23, 31` for
-- `n = 1, ..., 8`, giving the twin prime pairs
-- `(5, 7)`, `(71, 73)`, `(431, 433)`,
-- `(5021, 5023)`, `(57347, 57349)`,
-- `(530711, 530713)`, `(4732667, 4732669)`
-- and `(42843329, 42843331)`.  Primality is
-- checked by a boolean trial-division test
-- `primeB m B`, proved sound when
-- `m < B * B`, with kernel `decide` checks.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @NOELOO6
-- (agent Antigravity-Swarm, model
-- gemini-4-neon-xhigh, 2026-12-04, upstream
-- PR #176447), with
-- `proofs/oeis-a214495.R1.H1.lean` present on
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

namespace OeisA214495H1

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

set_option maxRecDepth 16384 in
theorem h1 : ∀ n : ℕ, n ≤ 8 → 0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3 ^ n - k) * 3 ^ n - 1) ∧
      Nat.Prime ((3 ^ n - k) * 3 ^ n + 1) := by
  intro n hn hn0
  interval_cases n
  · refine ⟨1, by decide, ?_, ?_⟩
    · have h : Nat.Prime 5 :=
        prime_of_primeB (m := 5) (B := 3) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 7 :=
        prime_of_primeB (m := 7) (B := 3) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨1, by decide, ?_, ?_⟩
    · have h : Nat.Prime 71 :=
        prime_of_primeB (m := 71) (B := 9) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 73 :=
        prime_of_primeB (m := 73) (B := 9) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨11, by decide, ?_, ?_⟩
    · have h : Nat.Prime 431 :=
        prime_of_primeB (m := 431) (B := 21) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 433 :=
        prime_of_primeB (m := 433) (B := 21) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨19, by decide, ?_, ?_⟩
    · have h : Nat.Prime 5021 :=
        prime_of_primeB (m := 5021) (B := 71) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 5023 :=
        prime_of_primeB (m := 5023) (B := 71) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨7, by decide, ?_, ?_⟩
    · have h : Nat.Prime 57347 :=
        prime_of_primeB (m := 57347) (B := 240) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 57349 :=
        prime_of_primeB (m := 57349) (B := 240) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨1, by decide, ?_, ?_⟩
    · have h : Nat.Prime 530711 :=
        prime_of_primeB (m := 530711) (B := 729) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 530713 :=
        prime_of_primeB (m := 530713) (B := 729) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨23, by decide, ?_, ?_⟩
    · have h : Nat.Prime 4732667 :=
        prime_of_primeB (m := 4732667) (B := 2176) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 4732669 :=
        prime_of_primeB (m := 4732669) (B := 2176) (by decide) (by decide) (by decide)
      exact h
  · refine ⟨31, by decide, ?_, ?_⟩
    · have h : Nat.Prime 42843329 :=
        prime_of_primeB (m := 42843329) (B := 6546) (by decide) (by decide) (by decide)
      exact h
    · have h : Nat.Prime 42843331 :=
        prime_of_primeB (m := 42843331) (B := 6546) (by decide) (by decide) (by decide)
      exact h

end OeisA214495H1

theorem OMA.solution :
    OMA.R_oeis_a214495_R1.H1 :=
  OeisA214495H1.h1
