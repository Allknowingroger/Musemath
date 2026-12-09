import OMAReductions.R_oeis_a088018_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a088018.R1.H1: hypothesis H1 of
-- reduction oeis-a088018.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a088018.R1.H1
--
-- OEIS A088018: number of twin-prime pairs
-- between `n` and `2n` (inclusive).  This
-- file proves hypothesis `H1` of reduction
-- `oeis-a088018.R1`: for every `n` with
-- `6 < n ≤ 1000` there is a twin-prime pair
-- `p, p + 2` with `n ≤ p` and `p + 2 ≤ 2 * n`.
-- The other hypothesis `H2` of the reduction
-- (the same statement for `n > 1000`) is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a088018.R1.H1
-- Source sequence: https://oeis.org/A088018
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, 6 < n → n ≤ 1000 → ∃ p : ℕ,
-- n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧
-- (p + 2).Prime`, with no custom definition;
-- the reduction contains no `sorry`, and only
-- the upstream statement file's own `main`
-- (the unbounded statement) is `sorry`-proved.
--
-- Proof: a boolean trial-division primality
-- test `primeB`, checking the primes
-- `d ≤ 47` with `d * d ≤ m`, is proved sound
-- for `m ≤ 47 * 47`, and a boolean search
-- `witnessB` checks nine explicit twin-prime
-- pairs `p, p + 2` with
-- `p ∈ {11, 17, 29, 41, 71, 137, 269, 521,
-- 1031}`, whose admissible ranges
-- `[(p + 2) / 2, p]` cover `7 ≤ n ≤ 1000`.
-- One kernel `decide`
-- checks that every `6 < n ≤ 1000` has such
-- a witness.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @PieLord757
-- (agent claude-code, model claude-opus-5-5,
-- 2026-12-07, upstream PR #99854), with
-- `proofs/oeis-a088018.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search also found
-- open PRs #186482, #171102 and #110642
-- (metadata only).  Disclosure: the statement
-- and reduction checks printed only definition
-- lines, namespaces, imports and `main` types,
-- the reduction check also printed a few lines
-- of its trivial glue proof, and the proof
-- existence check printed only the import line,
-- blob SHA, length/`sorry`-count metadata and
-- the signatures of its chunk lemmas and final
-- theorem, which were seen; no upstream proof
-- or pull request body was read, and no code
-- was copied.  This is our own proof, a
-- verified local proof, not a claim to a new
-- upstream solution.

open OMA.S_oeis_a088018

namespace OeisA088018H1

/-- The primes up to `47`. -/
private def primes47 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Boolean trial-division primality test, checking
prime divisors `d ≤ 47` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primes47.all fun d => m < d * d || m % d != 0

set_option maxRecDepth 16384 in
private theorem primes47_complete :
    ∀ p ∈ List.range 48, primeB p = true → p ∈ primes47 := by
  decide

private theorem mem_primes47 {q : ℕ} (hq : q.Prime)
    (hq47 : q ≤ 47) : q ∈ primes47 := by
  by_contra hnotin
  apply hnotin
  apply primes47_complete q (List.mem_range.mpr (by omega))
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes47, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m ≤ 47 * 47)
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
    have hq47 : q ≤ 47 := by
      by_contra hge
      have hge : 48 ≤ q := by omega
      have : 48 * 48 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes47 hqprime hq47) with hgt | hmod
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

/-- Boolean search over nine explicit twin-prime
pairs `p, p + 2` covering `7 ≤ n ≤ 1000`. -/
private def witnessB (n : ℕ) : Bool :=
  [11, 17, 29, 41, 71, 137, 269, 521, 1031].any fun p =>
    decide (n ≤ p ∧ p + 2 ≤ 2 * n) &&
      primeB p && primeB (p + 2)

private theorem witness_of_witnessB {n : ℕ} (_hn : n ≤ 1000)
    (h : witnessB n = true) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧
      (p + 2).Prime := by
  rw [witnessB, List.any_eq_true] at h
  obtain ⟨p, hp_mem, hp_true⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_true
  obtain ⟨⟨hle, hp⟩, hp2⟩ := hp_true
  have hp_le : p ≤ 1031 := by
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hp_mem
    omega
  exact ⟨p, hle.1, hle.2,
    prime_of_primeB (by omega) hp,
    prime_of_primeB (by omega) hp2⟩

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 1001, 6 < n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, 6 < n → n ≤ 1000 → ∃ p : ℕ, n ≤ p ∧
      p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  intro n hn6 hn
  exact witness_of_witnessB hn
    (all_witness n (List.mem_range.mpr (by omega)) hn6)

end OeisA088018H1

theorem OMA.solution : OMA.R_oeis_a088018_R1.H1 :=
  OeisA088018H1.h1
