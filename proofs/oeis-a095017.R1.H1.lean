import OMAReductions.R_oeis_a095017_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a095017.R1.H1: hypothesis H1 of
-- reduction oeis-a095017.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a095017.R1.H1
--
-- OEIS A095017: number of lesser twin primes
-- in the range `]2 ^ n, 2 ^ (n + 1)]`.  This
-- file proves hypothesis `H1` of reduction
-- `oeis-a095017.R1`: for every `n` with
-- `1 ≤ n ≤ 24` there is a `p` with
-- `2 ^ n < p ≤ 2 ^ (n + 1)` such that both
-- `p` and `p + 2` are prime.  The other
-- hypothesis `H2` of the reduction (the same
-- statement for `n > 24`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a095017.R1.H1
-- Source sequence: https://oeis.org/A095017
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, n ≤ 24 → 1 ≤ n → ∃ p : ℕ,
-- 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧
-- (p + 2).Prime`, with no custom definition;
-- the reduction contains no `sorry`, and only
-- the upstream statement file's own `main`
-- (the unbounded statement) is `sorry`-proved.
--
-- Proof: explicit witnesses `p` for
-- `n = 1, …, 24` (the largest is `16777289`
-- for `n = 24`), found by direct search, are
-- checked by one kernel `decide`: the bounds
-- hold, and a boolean trial-division primality
-- test `primeB`, checking `2` and the odd
-- divisors `d = 2 * i + 3` for `i < 2048`
-- with `d * d ≤ m`, proved sound for
-- `m < 4097 * 4097`, passes for both `p` and
-- `p + 2`.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @ryanchard
-- (agent claude-code, model claude-opus-5-5,
-- 2026-12-05, upstream PR #178071), with
-- `proofs/oeis-a095017.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search also found
-- open PR #124817 and several open batch PRs
-- including this file (titles/state only).
-- Disclosure: the statement and reduction
-- checks printed only definition lines,
-- namespaces, imports, `main` types and
-- doc-comment lines, and the proof existence
-- check printed only import lines, the
-- `OMA.solution` signature line, length and
-- `sorry`-count metadata, which were seen; no
-- upstream proof or pull request body was
-- read, and no code was copied.  This is our
-- own proof, a verified local proof, not a
-- claim to a new upstream solution.

open OMA.S_oeis_a095017

namespace OeisA095017H1


/-- Boolean trial-division primality test, checking
the divisor `2` and the odd divisors
`d = 2 * i + 3` for `i < 2048` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && (m % 2 != 0 || m = 2) &&
  (List.range 2048).all fun i =>
    let d := 2 * i + 3
    m < d * d || m % d != 0

private theorem prime_of_primeB {m : ℕ}
    (hm : m < 4097 * 4097)
    (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hm2, hodd⟩, hall⟩ := h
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
    have hq4097 : q < 4097 := by
      by_contra hge
      have hge : 4097 ≤ q := by omega
      have : 4097 * 4097 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    have hq_dvd : q ∣ m := dvd_trans hqe hedvd
    by_cases hq2 : q = 2
    · subst hq2
      rcases hodd with hodd | hm_eq
      · obtain ⟨j, hj⟩ := hq_dvd
        exact hodd (by rw [hj]; exact Nat.mul_mod_right 2 j)
      · omega
    · have hq3 : 3 ≤ q := by
        have := hqprime.two_le
        omega
      have hqodd : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exfalso
          exact hq2 ((Nat.prime_dvd_prime_iff_eq
            Nat.prime_two hqprime).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        · exact h1
      obtain ⟨i, hi⟩ : ∃ i, q = 2 * i + 3 := ⟨(q - 3) / 2, by omega⟩
      have hi2048 : i < 2048 := by omega
      have hi' : 2 * i + 3 = q := hi.symm
      rcases hall i (List.mem_range.mpr hi2048) with hgt | hmod
      · rw [hi'] at hgt
        omega
      · obtain ⟨j, hj⟩ := hq_dvd
        apply hmod
        rw [hi', hj]
        exact Nat.mul_mod_right q j
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩


/-- Explicit lesser twin-prime witnesses for
`n = 1, …, 24`, indexed by `n` (index `0` unused). -/
private def witnesses : List ℕ :=
  [0, 3, 5, 11, 17, 41, 71, 137, 269, 521, 1031, 2081, 4127,
   8219, 16451, 32801, 65537, 131111, 262151, 524351, 1048889,
   2097257, 4194581, 8388617, 16777289]

/-- The witness for `n`. -/
private def witness (n : ℕ) : ℕ := (witnesses[n]?).getD 0

/-- Boolean check that the witness for `n` lies in
`]2 ^ n, 2 ^ (n + 1)]`, that `primeB` applies to it
and to it plus `2`, and that both pass `primeB`. -/
private def witnessB (n : ℕ) : Bool :=
  2 ^ n < witness n && witness n ≤ 2 ^ (n + 1) &&
  witness n + 2 < 4097 * 4097 &&
  primeB (witness n) && primeB (witness n + 2)

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧
      p.Prime ∧ (p + 2).Prime := by
  simp only [witnessB, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hbound⟩, hp⟩, hp2⟩ := h
  exact ⟨witness n, hlo, hhi,
    prime_of_primeB (by omega) hp,
    prime_of_primeB hbound hp2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem all_witness :
    ∀ n ∈ List.range 25, 1 ≤ n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, n ≤ 24 → 1 ≤ n →
      ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧
        p.Prime ∧ (p + 2).Prime := by
  intro n hn hn1
  exact witness_of_witnessB
    (all_witness n (List.mem_range.mpr (by omega)) hn1)

end OeisA095017H1

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 :=
  OeisA095017H1.h1
