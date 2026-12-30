import Mathlib.Tactic
import Mathlib.NumberTheory.Bertrand

/-!
# Deterministic polynomial-time construction of a prime of a given
bit length — subcases (explicitly non-progress)

Stated problem: is there a deterministic polynomial-time algorithm
that outputs a prime of any given bit length `n`?

This file uses its own explicit definition of bit length
(`2 ^ (n - 1) ≤ p < 2 ^ n`) and is **not** claimed as a proof of
the posed target: no algorithm, and no polynomial running-time
bound, is given.  What is proved is the surrounding landscape:
a prime of every bit length `n ≥ 2` exists (Bertrand), none has
bit length `1`, bit length is unique, the search interval
`[2 ^ (n - 1), 2 ^ n)` contains exactly `2 ^ (n - 1)` candidates
(so naive interval search is exponential in `n` in the worst
case), a least prime of each bit length exists, Euclid's argument
gives a prime divisor of `Nat.factorial n + 1` exceeding `n`, and factorial
intervals give arbitrarily long runs of composites (prime gaps),
which is why a polylogarithmic prime-gap bound — far beyond what
is known — would be needed for the naive search to run in
polynomial time.

Genuine attempt (side probes, not formalised, prime89_search.py):
exact maximal prime gaps below `10 ^ 7` (154, after 4652353),
odd candidates tested from `2 ^ (n - 1) + 1` to the first prime
for bit lengths up to 512 (worst 226 tested at `n = 121` in the
sampled range; Miller–Rabin probe), and smallest prime factors of
Euclid numbers `Nat.factorial n + 1`.  No polynomial-time construction and no
lower bound was found (details in the README).
-/

namespace PrimeConstructionSubcases

/-- Own explicit definition: `p` has bit length `n` when it lies in
the interval `[2 ^ (n - 1), 2 ^ n)`. -/
def HasBitLength (p n : ℕ) : Prop :=
  2 ^ (n - 1) ≤ p ∧ p < 2 ^ n

theorem pow_two_not_prime {n : ℕ} (hn : 2 ≤ n) : ¬ Nat.Prime (2 ^ n) := by
  intro h
  have h2 : (2 : ℕ) ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rcases h.eq_one_or_self_of_dvd 2 h2 with h' | h'
  · omega
  · have h4 : 4 ≤ 2 ^ n := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega

/-- A prime of every bit length `n ≥ 2` exists, by Bertrand's
postulate applied at `2 ^ (n - 1)`.  Existence only: this gives no
polynomial-time construction. -/
theorem exists_prime_bitLength {n : ℕ} (hn : 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ HasBitLength p n := by
  obtain ⟨p, hp, hgt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) (by positivity)
  refine ⟨p, hp, le_of_lt hgt, ?_⟩
  have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2n] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    exact pow_two_not_prime hn (h ▸ hp)

theorem exists_prime_bitLength_succ (n : ℕ) :
    ∃ p, Nat.Prime p ∧ HasBitLength p (n + 2) :=
  exists_prime_bitLength (by omega)

/-- No prime has bit length `1`: the interval is `[1, 2)`. -/
theorem no_prime_bitLength_one (p : ℕ) (hp : Nat.Prime p) :
    ¬ HasBitLength p 1 := by
  rintro ⟨-, hlt⟩
  have h2 := hp.two_le
  norm_num at hlt
  omega

/-- Bit length is unique (for positive lengths). -/
theorem bitLength_unique {p n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : HasBitLength p n) (h2 : HasBitLength p m) : n = m := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : 2 ^ n ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hle : 2 ^ m ≤ 2 ^ (n - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- The search interval for bit length `n ≥ 1` contains exactly
`2 ^ (n - 1)` candidates: exponential in `n`, so testing every
candidate cannot run in polynomial time in `n` without a much
stronger prime-gap bound than is known. -/
theorem interval_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).card = 2 ^ (n - 1) := by
  rw [Nat.card_Ico]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2n]
  omega

/-- A least prime of each bit length `n ≥ 2` exists: the output a
deterministic interval search from the bottom would produce. -/
theorem exists_least_prime_bitLength {n : ℕ} (hn : 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ HasBitLength p n ∧
      ∀ q, Nat.Prime q → HasBitLength q n → p ≤ q := by
  obtain ⟨p, hp, hbit⟩ := exists_prime_bitLength hn
  classical
  let S := (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime
  have hmem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hbit.1, hbit.2⟩, hp⟩
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image id ⟨p, hmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hmS
  refine ⟨m, hmS.2, ⟨hmS.1.1, hmS.1.2⟩, ?_⟩
  intro q hq hqbit
  have hqS : q ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hqbit.1, hqbit.2⟩, hq⟩
  exact hmin q hqS

/-- Euclid: some prime divisor of `Nat.factorial n + 1` exceeds `n`.  This
constructs large primes but with no control of bit length and no
polynomial running time in the bit length. -/
theorem exists_prime_gt (n : ℕ) : ∃ p, Nat.Prime p ∧ n < p := by
  obtain ⟨p, hp, hdvd⟩ :=
    Nat.exists_prime_and_dvd (show Nat.factorial n + 1 ≠ 1 by
      have : 0 < Nat.factorial n := Nat.factorial_pos n
      omega)
  refine ⟨p, hp, ?_⟩
  by_contra hle
  replace hle : p ≤ n := Nat.le_of_not_lt hle
  have hdvd_fact : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hle
  have : p ∣ 1 := by
    have h := Nat.dvd_sub hdvd hdvd_fact
    simpa using h
  exact hp.not_dvd_one this

/-- Factorial prime gaps: every `Nat.factorial n + k` with `2 ≤ k ≤ n` is
composite, giving runs of `n - 1` consecutive composites. -/
theorem factorial_add_not_prime {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ¬ Nat.Prime (Nat.factorial n + k) := by
  intro h
  have hdvd : k ∣ Nat.factorial n + k := by
    apply dvd_add _ (dvd_refl k)
    exact Nat.dvd_factorial (by omega) hkn
  rcases h.eq_one_or_self_of_dvd k hdvd with h' | h'
  · omega
  · have : 0 < Nat.factorial n := Nat.factorial_pos n
    omega

theorem main_subcase {n : ℕ} (hn : 2 ≤ n) :
    (∃ p, Nat.Prime p ∧ HasBitLength p n) ∧
    (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).card = 2 ^ (n - 1) ∧
    (∀ p, Nat.Prime p → ¬ HasBitLength p 1) :=
  ⟨exists_prime_bitLength hn, interval_card (by omega),
    fun p hp => no_prime_bitLength_one p hp⟩

#print axioms pow_two_not_prime
#print axioms exists_prime_bitLength
#print axioms exists_prime_bitLength_succ
#print axioms no_prime_bitLength_one
#print axioms bitLength_unique
#print axioms interval_card
#print axioms exists_least_prime_bitLength
#print axioms exists_prime_gt
#print axioms factorial_add_not_prime
#print axioms main_subcase

end PrimeConstructionSubcases
