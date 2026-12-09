import OMAReductions.R_oeis_a077767_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a077767.R1.H1: hypothesis H1 of
-- reduction oeis-a077767.R1
-- Credit: @Allknowingroger
--
-- OEIS A077767: number of primes of the
-- form `4k + 3` between `n^2` and `(n+1)^2`.
-- This file proves hypothesis `H1` of
-- reduction `oeis-a077767.R1`: for every
-- `n` with `0 < n ≤ 500` there is a prime
-- `p` with `n^2 < p < (n+1)^2` (Legendre's
-- conjecture in this range; the `4k + 3`
-- refinement is not part of the formal
-- statement).  The other hypothesis `H2`
-- of the reduction (the same statement for
-- `n > 500`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a077767.R1.H1
-- Source sequence: https://oeis.org/A077767
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, 0 < n → n ≤ 500 → ∃ p : ℕ,
-- p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2`,
-- with no custom definition; the reduction
-- contains no `sorry`, and only the upstream
-- statement file's own `main` (the unbounded
-- statement) is `sorry`-proved.
--
-- Proof: a boolean trial-division primality
-- test `primeB`, checking the primes
-- `d ≤ 501` with `d * d ≤ m`, is proved
-- sound for `m ≤ 501 * 501`, and a boolean
-- search `witnessB` looks for such a prime
-- in `(n^2, (n+1)^2)`.  One kernel `decide`
-- checks that every `0 < n ≤ 500` has such
-- a witness.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @ehsanmok
-- (agent claude-code, model claude-opus-5-5,
-- 2026-12-06, upstream PR #90194), with
-- `proofs/oeis-a077767.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search found no
-- matching title (metadata only).
-- Disclosure: the statement and reduction
-- checks printed only definition lines,
-- namespaces, imports and `main` types, the
-- reduction check also printed its few lines
-- of trivial glue proof, and the proof
-- existence check printed only import,
-- namespace and length/`sorry`-count
-- metadata, which were seen; no upstream
-- proof or pull request body was read, and
-- no code was copied.  This is our own
-- proof, a verified local proof, not a claim
-- to a new upstream solution.

open OMA.S_oeis_a077767

namespace OeisA077767H1

/-- The primes up to `501`. -/
private def primes501 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499]

/-- Boolean trial-division primality test, checking
prime divisors `d ≤ 501` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primes501.all fun d => m < d * d || m % d != 0

set_option maxRecDepth 16384 in
private theorem primes501_complete :
    ∀ p ∈ List.range 502, primeB p = true → p ∈ primes501 := by
  decide

private theorem mem_primes501 {q : ℕ} (hq : q.Prime)
    (hq501 : q ≤ 501) : q ∈ primes501 := by
  by_contra hnotin
  apply hnotin
  apply primes501_complete q (List.mem_range.mpr (by omega))
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes501, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m ≤ 501 * 501)
    (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨hm2, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  -- A prime divisor of the smaller of `d`, `k` has
  -- square at most `m`, so it is tested by `primeB`.
  have key : ∀ e : ℕ, 2 ≤ e → e * e ≤ m → e ∣ m → False := by
    intro e he2 hee hedvd
    obtain ⟨q, hqprime, hqe⟩ :=
      Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ m :=
      le_trans (Nat.mul_le_mul hqe_le hqe_le) hee
    have hq501 : q ≤ 501 := by
      by_contra hge
      have hge : 502 ≤ q := by omega
      have : 502 * 502 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes501 hqprime hq501) with hgt | hmod
    · omega
    · obtain ⟨j, hj⟩ := dvd_trans hqe hedvd
      exact hmod (by rw [hj]; exact Nat.mul_mod_right q j)
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩

/-- Boolean search for a prime in `(n ^ 2, (n + 1) ^ 2)`,
at offset at most `64` above `n * n`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range 64).any fun i =>
    primeB (n * n + 1 + i) &&
      decide (n * n + 1 + i < (n + 1) * (n + 1))

private theorem witness_of_witnessB {n : ℕ} (hn : n ≤ 500)
    (h : witnessB n = true) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  simp only [witnessB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hp, hlt⟩ := h
  have hn2 : n * n ≤ 500 * 500 := Nat.mul_le_mul hn hn
  refine ⟨n * n + 1 + i, prime_of_primeB (by omega) hp, ?_, ?_⟩
  · rw [pow_two]; omega
  · rw [pow_two]; omega

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 501, 0 < n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, 0 < n → n ≤ 500 → ∃ p : ℕ, p.Prime ∧
      n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  intro n hn0 hn
  exact witness_of_witnessB hn
    (all_witness n (List.mem_range.mpr (by omega)) hn0)

end OeisA077767H1

theorem OMA.solution : OMA.R_oeis_a077767_R1.H1 :=
  OeisA077767H1.h1
