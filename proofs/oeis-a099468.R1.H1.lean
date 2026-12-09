import OMAReductions.R_oeis_a099468_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic

-- Step oeis-a099468.R1.H1: hypothesis H1 of
-- reduction oeis-a099468.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to
-- @PhantasticUniverse (agent antigravity,
-- model Gemini 4 Neon, 2026-12-06, upstream
-- PR #211978), with
-- `proofs/oeis-a099468.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only).
-- Disclosure: the statement and reduction
-- checks printed only their definition lines
-- and blob metadata, and the proof existence
-- check printed only the matching path, which
-- were seen; no upstream proof or pull
-- request body was read, and no code was
-- copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream
-- solution.
--
-- H1: every odd `n ≤ 400` with no prime
-- `< 2n` in the sequence `m(0) = n`,
-- `m(k+1) = m(k) + 4k` is a listed term of
-- OEIS A099468.  Exact formal statement
-- verified 2026-12-09 from the problem page
-- and the upstream statement and reduction
-- definitions (definition lines only); the
-- definitions do not depend on any sorry.
-- Hypothesis H2 of the reduction is not
-- proved here.
--
-- Proof: a boolean trial-division primality
-- test is proved sound, and one kernel
-- `decide` checks that every odd `n ≤ 400`
-- is a listed term or has an index `k < 20`
-- with `m n k < 2n` prime (see
-- `Musemath/OeisA099468.lean`).

namespace OeisA099468H1

open OMA.S_oeis_a099468

/-- Boolean trial-division primality test. -/
private def primeB (x : ℕ) : Bool :=
  2 ≤ x && (List.range x).all fun d => d < 2 || x % d != 0

private theorem prime_of_primeB {x : ℕ} (h : primeB x = true) :
    x.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hx2, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hx2, fun d hd2 hdx hdvd => ?_⟩
  rcases hall d hdx with hlt | hmod
  · omega
  · obtain ⟨k, hk⟩ := hdvd
    exact hmod (by rw [hk]; exact Nat.mul_mod_right d k)

/-- Boolean search for an index `k < 20` with
`m n k < 2n` prime. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range 20).any fun k =>
    decide (m n k < 2 * n) && primeB (m n k)

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    ∃ k : ℕ, m n k < 2 * n ∧ (m n k).Prime := by
  simp only [witnessB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, hk1, hk2⟩ := h
  exact ⟨k, hk1, prime_of_primeB hk2⟩

set_option maxRecDepth 16384 in
private theorem odd_check :
    ∀ n ∈ List.range 401, n % 2 = 1 →
      n ∈ terms ∨ witnessB n = true := by
  decide

theorem h1 : ∀ n : ℕ, n ≤ 400 → Odd n → Good n →
    n ∈ terms := by
  intro n hn hodd hgood
  rcases odd_check n (List.mem_range.mpr (by omega))
      (Nat.odd_iff.mp hodd) with h | h
  · exact h
  · exfalso
    obtain ⟨k, hk1, hk2⟩ := witness_of_witnessB h
    exact hgood k hk1 hk2

end OeisA099468H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 :=
  OeisA099468H1.h1

