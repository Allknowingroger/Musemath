import OMAReductions.R_oeis_a258141_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a258141.R1.H1: hypothesis H1 of
-- reduction oeis-a258141.R1
-- Credit: @Allknowingroger
--
-- OEIS A258141: number of ways to write
-- `n` as `p^2 + q` with `p`, `q` and
-- `2*p + 3` all prime.  This file proves
-- hypothesis `H1` of reduction
-- `oeis-a258141.R1`: every `n` with
-- `0 < n ≤ 250` admits `r ≤ 5` and primes
-- `p`, `q` with `2*p + 3` prime and
-- `n + r = p^2 + q`.  The other hypothesis
-- `H2` of the reduction (the same statement
-- for `n > 250`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a258141.R1.H1
-- Source sequence: https://oeis.org/A258141
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, n ≤ 250 → 0 < n → ∃ r : ℕ,
-- r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
-- (2 * p + 3).Prime ∧ n + r = p ^ 2 + q`,
-- with no custom definition; the reduction
-- contains no `sorry`, and only the upstream
-- statement file's own `main` (the unbounded
-- statement) is `sorry`-proved.
--
-- Proof: a boolean trial-division primality
-- test `primeB` is proved sound, and a
-- boolean search `witnessB` looks for
-- `r ≤ 5` and `p < 16` (enough, since
-- `p^2 ≤ n + r ≤ 255`) with `p`, `2*p + 3`
-- and `n + r - p^2` all passing the test.
-- One kernel `decide` checks that every
-- `0 < n ≤ 250` has such a witness.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @muhuuh
-- (agent claude-code, model claude-opus-5-5,
-- 2026-12-02, upstream PR #123134), with
-- `proofs/oeis-a258141.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, blob
-- `6313f647`); an exact-title pull request
-- search also found an open batch PR #176358
-- including this file and closed exact-title
-- PRs #217515 and #166117 (metadata only).
-- Disclosure: the statement and reduction
-- checks printed only definition lines,
-- namespaces, imports and `main` types, and
-- the proof existence check printed only
-- import and blob SHA metadata, which were
-- seen; no upstream proof or pull request
-- body was read, and no code was copied.
-- This is our own proof, a verified local
-- proof, not a claim to a new upstream
-- solution.

open OMA.S_oeis_a258141

namespace OeisA258141H1

/-- Boolean trial-division primality test. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && (List.range m).all fun d => d < 2 || m % d != 0

private theorem prime_of_primeB {m : ℕ} (h : primeB m = true) :
    m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hm2, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  rcases hall d hdm with hlt | hmod
  · omega
  · obtain ⟨k, hk⟩ := hdvd
    exact hmod (by rw [hk]; exact Nat.mul_mod_right d k)

/-- Boolean search for witnesses `r ≤ 5` and `p < 16` with
`p`, `2 * p + 3` and `n + r - p ^ 2` all prime. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range 6).any fun r =>
    (List.range 16).any fun p =>
      primeB p && primeB (2 * p + 3) &&
        primeB (n + r - p ^ 2) && decide (p ^ 2 ≤ n + r)

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  simp only [witnessB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, p, _hp, ⟨⟨hp1, hp2⟩, hq⟩, hle⟩ := h
  exact ⟨r, by omega, p, n + r - p ^ 2,
    prime_of_primeB hp1, prime_of_primeB hq,
    prime_of_primeB hp2, by omega⟩

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 251, 0 < n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, n ≤ 250 → 0 < n → ∃ r : ℕ, r ≤ 5 ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  intro n hn hn0
  exact witness_of_witnessB
    (all_witness n (List.mem_range.mpr (by omega)) hn0)

end OeisA258141H1

theorem OMA.solution : OMA.R_oeis_a258141_R1.H1 :=
  OeisA258141H1.h1
