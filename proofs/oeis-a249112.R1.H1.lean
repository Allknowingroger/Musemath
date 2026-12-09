import OMAReductions.R_oeis_a249112_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a249112.R1.H1: hypothesis H1 of
-- reduction oeis-a249112.R1
-- Credit: @Allknowingroger
--

-- -- # Left to Solve step oeis-a249112.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a249112.R1`: for every `n` with
-- `1 ≤ n ≤ 200` there are `k₁ k₂` with
-- `0 < k₁ < k₂` such that `n + k₁ * (k₁ + 1) / 2`
-- and `n + k₂ * (k₂ + 1) / 2` are both prime,
-- i.e. `n` plus a triangular number is prime for
-- two distinct positive triangular indices. The
-- other hypothesis of the reduction (`H2`, the
-- same statement for `200 < n`) is not proved
-- here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a249112.R1.H1
-- Source sequence: https://oeis.org/A249112
-- Exact formal statement verified 2026-12-09
-- from upstream statement/reduction definition
-- lines only, with reduction proof lines
-- filtered out before printing: there is no
-- custom definition, and `H1` is
-- `∀ n : ℕ, n ≤ 200 → (1 ≤ n → ∃ k₁ k₂ : ℕ,
-- 0 < k₁ ∧ k₁ < k₂ ∧
-- (n + k₁ * (k₁ + 1) / 2).Prime ∧
-- (n + k₂ * (k₂ + 1) / 2).Prime)`
-- (statement `sorry` count 1, only statement
-- `main`; reductions `sorry` count 0).
--
-- Proof: a boolean witness search over
-- `k₁, k₂ < 56` (the largest second witness
-- needed is `k₂ = 55`, at `n = 159`), with
-- primality tested by trial division by the
-- primes up to `47` — sound here since every
-- value tested is at most `200 + 55 * 56 / 2 =
-- 1740 ≤ 47 * 47` — checked for all
-- `1 ≤ n ≤ 200` by kernel `decide`.
--
-- Duplicate status:
-- `proofs/oeis-a249112.R1.H1.lean` is present on
-- upstream `lefttosolve2/open-math-agents` main
-- (existence/metadata only, 14241 chars,
-- `sorry` count 0, blob `52b9d407`), and PR
-- #116718 with that exact title is closed and
-- merged, by @josusanmartin (title/state only,
-- body filtered out). Disclosure: the
-- statement/reduction checks printed only
-- definition lines, namespaces, imports and
-- `main`/`H1`/`H2` types, with reduction proof
-- lines filtered out before printing; a
-- semantic issue search returned unrelated
-- issue titles only, with no exact-title match.
-- No upstream proof, pull request or reduction
-- body was read, and no code was copied. This
-- is our own proof, not a claim to a new
-- upstream solution.

namespace OeisA249112H1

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
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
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

/-- Boolean search over triangular indices
`k₁, k₂ < 56` for two primes `n + k * (k + 1) / 2`. -/
private def hasSecond (n k₁ : ℕ) : Bool :=
  (List.range 56).any fun k₂ =>
    k₁ < k₂ && primeB (n + k₂ * (k₂ + 1) / 2)

private def witnessB (n : ℕ) : Bool :=
  (List.range 56).any fun k₁ =>
    0 < k₁ && primeB (n + k₁ * (k₁ + 1) / 2) &&
    hasSecond n k₁

private theorem witness_of_witnessB {n : ℕ} (hn : n ≤ 200)
    (h : witnessB n = true) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧
      (n + k₂ * (k₂ + 1) / 2).Prime := by
  simp only [witnessB, hasSecond, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨k₁, hk₁_mem, ⟨hk₁_pos, hp₁⟩, hk₂_any⟩ := h
  obtain ⟨k₂, hk₂_mem, hk₁₂, hp₂⟩ := hk₂_any
  have bound : ∀ k : ℕ, k < 56 →
      n + k * (k + 1) / 2 ≤ 47 * 47 := by
    intro k hk
    have h1 : k * (k + 1) / 2 ≤ 55 * 56 / 2 := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  exact ⟨k₁, k₂, hk₁_pos, hk₁₂,
    prime_of_primeB (bound k₁ hk₁_mem) hp₁,
    prime_of_primeB (bound k₂ hk₂_mem) hp₂⟩

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 201, 1 ≤ n → witnessB n = true := by
  decide

theorem h1 : ∀ n : ℕ, n ≤ 200 →
    (1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧
      (n + k₂ * (k₂ + 1) / 2).Prime) := by
  intro n hn200 hn1
  exact witness_of_witnessB hn200
    (all_witness n (List.mem_range.mpr (by omega)) hn1)

end OeisA249112H1

theorem OMA.solution : OMA.R_oeis_a249112_R1.H1 :=
  OeisA249112H1.h1
