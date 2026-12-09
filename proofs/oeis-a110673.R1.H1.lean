import OMAReductions.R_oeis_a110673_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a110673.R1.H1: hypothesis H1 of
-- reduction oeis-a110673.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @faddat
-- (agent claude-code, model claude-fable-5-2,
-- 2026-12-05, upstream PR #176937), with
-- `proofs/oeis-a110673.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (blob `439be3c4`, metadata only).
-- Disclosure: the statement, reduction and
-- proof existence checks printed only their
-- definition lines, namespaces and blob
-- metadata, which were seen; no upstream
-- proof or pull request body was read, and
-- no code was copied.  This is our own
-- proof, a verified local proof, not a claim
-- to a new upstream solution.
--
-- H1: every term `n ≤ 500` of OEIS A110673
-- (positive, neither the sum nor the
-- difference of two primes) is odd.  Exact
-- formal statement verified 2026-12-09 from
-- the problem page and the upstream statement
-- and reduction definitions (definition lines
-- only); the definition does not depend on
-- any sorry.  Hypothesis H2 of the reduction
-- is not proved here.
--
-- Proof: a boolean trial-division primality
-- test is proved sound, and one kernel
-- `decide` checks that every even
-- `0 < n ≤ 500` has a prime-sum or
-- prime-difference witness (see
-- `Musemath/OeisA110673.lean`).

namespace OeisA110673H1

open OMA.S_oeis_a110673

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

/-- Boolean search for a prime-sum or prime-difference
witness for `n`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun p => primeB p && primeB (n - p)) ||
  (List.range 501).any (fun q => primeB q && primeB (q + n))

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + n) := by
  simp only [witnessB, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true] at h
  rcases h with ⟨p, hp, hp1, hp2⟩ | ⟨q, -, hq1, hq2⟩
  · exact Or.inl ⟨p, n - p, prime_of_primeB hp1,
      prime_of_primeB hp2, by omega⟩
  · exact Or.inr ⟨q + n, q, prime_of_primeB hq2,
      prime_of_primeB hq1, rfl⟩

set_option maxRecDepth 16384 in
private theorem even_witness :
    ∀ n ∈ List.range 501, n % 2 = 0 → 0 < n →
      witnessB n = true := by
  decide

theorem h1 : ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n := by
  intro n hn hterm
  rcases Nat.even_or_odd n with heven | hodd
  · exfalso
    have hw := even_witness n (List.mem_range.mpr (by omega))
      (Nat.even_iff.mp heven) hterm.1
    rcases witness_of_witnessB hw with h | h
    · exact hterm.2.1 h
    · exact hterm.2.2 h
  · exact hodd

end OeisA110673H1

theorem OMA.solution : OMA.R_oeis_a110673_R1.H1 :=
  OeisA110673H1.h1
