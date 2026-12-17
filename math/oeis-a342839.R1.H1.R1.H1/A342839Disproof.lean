/-
Left to Solve oeis-a342839.R1.H1.R1.H1 — DISPROOF of the stated step.

Stated H1 (statement lines only, as dealt by the desk):
  ∀ n : ℕ, 88_783 < n → n ≤ 1_000_000 →
    let z := Real.log n
    (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3

This is false at n = 88788: π(88788) = 8596, while
88788 * (1/z + 1/z² + 2/z³) > 8596 for z = log 88788 ≈ 11.39401.
(The form is Dusart's upper-bound shape with the inequality reversed.)

Proof: own trial-division prime checker (primes 3..293), prime count
in nine blocks verified by kernel `decide`, exp-series bounds for
11 ≤ log 88788 ≤ 11.3945.  No sorry / native_decide.
Independent work; handoffs/reviews/upstream proof bodies not read.
Crowding unverified (desk metadata carries no open-PR count).
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace A342839

/-- Odd primes up to 293 (293² < 88788 < 307²). -/
def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

/-- Trial-division primality test, correct for n ≤ 88788. -/
def isPrimeB (n : ℕ) : Bool :=
  n == 2 || (3 ≤ n && n % 2 == 1 &&
    smallPrimes.all (fun p => p * p > n || n % p != 0))

set_option maxRecDepth 10000 in
theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

set_option maxRecDepth 10000 in
theorem mem_smallPrimes_of_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hle : q ≤ 307) : q ∈ smallPrimes := by
  have h : ∀ q ∈ List.range 308, q.Prime → q = 2 ∨ q ∈ smallPrimes := by
    decide
  rcases h q (List.mem_range.mpr (by omega)) hq with rfl | hmem
  · exact absurd rfl h2
  · exact hmem

theorem isPrimeB_iff {n : ℕ} (hn : n ≤ 88788) :
    isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h2 | ⟨⟨h3, hodd⟩, hall⟩
    · rw [h2]; exact Nat.prime_two
    · by_contra hnp
      -- least prime factor q of n satisfies q * q ≤ n
      set q := n.minFac with hqdef
      have hqprime : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ n := Nat.minFac_dvd n
      have hqltn : q < n := by
        have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
        have hqne : q ≠ n := by
          intro hqeq; rw [hqeq] at hqprime; exact hnp hqprime
        omega
      obtain ⟨m, hm⟩ := hqdvd
      have hm1 : 1 < m := by
        have hm0 : m ≠ 0 := by
          rintro rfl; simp at hm; omega
        have hmne1 : m ≠ 1 := by
          rintro rfl; simp at hm; omega
        omega
      obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hqr : q ≤ r :=
        Nat.minFac_le_of_dvd hrprime.two_le (hrdvd.trans ⟨q, by rw [hm]; ring⟩)
      have hrm : r ≤ m := Nat.le_of_dvd (by omega) hrdvd
      have hqq : q * q ≤ n := by
        calc q * q ≤ q * m := Nat.mul_le_mul_left q (le_trans hqr hrm)
          _ = n := hm.symm
      have hqodd : q ≠ 2 := by
        intro hq2
        rw [hq2] at hm
        omega
      have hqle : q ≤ 307 := by
        by_contra hgt
        push Not at hgt
        have h308 : 308 * 308 ≤ q * q := Nat.mul_le_mul hgt hgt
        omega
      have hqmem : q ∈ smallPrimes := mem_smallPrimes_of_prime hqprime hqodd hqle
      have := List.all_eq_true.mp hall q hqmem
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
      rcases this with hgt | hne
      · omega
      · exact hne (Nat.mod_eq_zero_of_dvd ⟨m, hm⟩)
  · intro hp
    simp only [isPrimeB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases h2 : n = 2
    · exact Or.inl h2
    · have hple := hp.two_le
      refine Or.inr ⟨⟨by omega, ?_⟩, ?_⟩
      · rcases Nat.even_or_odd n with hev | hodd
        · obtain ⟨k, hk⟩ := hev
          rcases hp.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩ with h | h
          · omega
          · exact absurd h.symm h2
        · obtain ⟨k, hk⟩ := hodd; omega
      · rw [List.all_eq_true]
        intro p hpmem
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        by_cases hpp : p * p > n
        · exact Or.inl hpp
        · refine Or.inr ?_
          intro hmod
          have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
          have hpprime : p.Prime := smallPrimes_prime p hpmem
          rcases hp.eq_one_or_self_of_dvd p hpdvd with h | h
          · exact absurd h (by
              have := hpprime.two_le; omega)
          · -- p = n, but p * p ≤ n and p ≥ 3
            have hp3 : 3 ≤ p := by
              have hmem := hpmem
              simp [smallPrimes] at hmem
              omega
            nlinarith [hpp, h]

/-- Boolean prime count over a block. -/
def countB (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => countB lo len + if isPrimeB (lo + len) then 1 else 0

theorem count_block (lo len : ℕ) (h : lo + len ≤ 88789) :
    Nat.count (fun k => Nat.Prime (lo + k)) len = countB lo len := by
  induction len with
  | zero => simp [countB, Nat.count]
  | succ len ih =>
    rw [Nat.count_succ, ih (by omega)]
    have hcb : countB lo (len + 1)
        = countB lo len + if isPrimeB (lo + len) then 1 else 0 := rfl
    rw [hcb]
    by_cases hb : isPrimeB (lo + len) = true
    · rw [if_pos hb, if_pos ((isPrimeB_iff (by omega)).mp hb)]
    · rw [if_neg hb, if_neg]
      intro hp
      exact hb ((isPrimeB_iff (by omega)).mpr hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block0 : countB 0 10000 = 1229 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block1 : countB 10000 10000 = 1033 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block2 : countB 20000 10000 = 983 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block3 : countB 30000 10000 = 958 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block4 : countB 40000 10000 = 930 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block5 : countB 50000 10000 = 924 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block6 : countB 60000 10000 = 878 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block7 : countB 70000 10000 = 902 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block8 : countB 80000 8789 = 759 := by decide

theorem primeCounting_88788 : Nat.primeCounting 88788 = 8596 := by
  have h : Nat.primeCounting 88788 = Nat.count Nat.Prime 88789 := rfl
  rw [h]
  have step : ∀ a b : ℕ, Nat.count Nat.Prime (a + b)
      = Nat.count Nat.Prime a + Nat.count (fun k => Nat.Prime (a + k)) b :=
    fun a b => Nat.count_add Nat.Prime a b
  have e1 : (88789 : ℕ) = 80000 + 8789 := by norm_num
  have e2 : (80000 : ℕ) = 70000 + 10000 := by norm_num
  have e3 : (70000 : ℕ) = 60000 + 10000 := by norm_num
  have e4 : (60000 : ℕ) = 50000 + 10000 := by norm_num
  have e5 : (50000 : ℕ) = 40000 + 10000 := by norm_num
  have e6 : (40000 : ℕ) = 30000 + 10000 := by norm_num
  have e7 : (30000 : ℕ) = 20000 + 10000 := by norm_num
  have e8 : (20000 : ℕ) = 10000 + 10000 := by norm_num
  have e9 : (10000 : ℕ) = 0 + 10000 := by norm_num
  rw [e1, step, count_block 80000 8789 (by norm_num), block8,
    e2, step, count_block 70000 10000 (by norm_num), block7,
    e3, step, count_block 60000 10000 (by norm_num), block6,
    e4, step, count_block 50000 10000 (by norm_num), block5,
    e5, step, count_block 40000 10000 (by norm_num), block4,
    e6, step, count_block 30000 10000 (by norm_num), block3,
    e7, step, count_block 20000 10000 (by norm_num), block2,
    e8, step, count_block 10000 10000 (by norm_num), block1,
    e9, step, count_block 0 10000 (by norm_num), block0]
  simp [Nat.count]

theorem log_lower : (11 : ℝ) ≤ Real.log 88788 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 11 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc (Real.exp 1) ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 := by
        apply pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le
    _ ≤ 88788 := by norm_num

theorem log_upper : Real.log 88788 ≤ 11.3945 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : (11.3945 : ℝ) = 11 + 0.3945 := by norm_num
  rw [hsplit, Real.exp_add]
  have h1 : Real.exp 11 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp : (2.71828 : ℝ) ^ 11 ≤ Real.exp 11 := by
    rw [h1]
    apply pow_le_pow_left₀ (by norm_num)
    linarith [Real.exp_one_gt_d9]
  have hseries : (∑ i ∈ Finset.range 8, (0.3945 : ℝ) ^ i / (Nat.factorial i : ℝ))
      ≤ Real.exp 0.3945 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 8
  calc (88788 : ℝ) ≤ (2.71828 : ℝ) ^ 11 *
        (∑ i ∈ Finset.range 8, (0.3945 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
        norm_num [Finset.sum_range_succ]
    _ ≤ Real.exp 11 * Real.exp 0.3945 :=
        mul_le_mul hexp hseries (by positivity) (Real.exp_nonneg 11)

/-- The stated H1 is false: counterexample n = 88788. -/
theorem not_h1 :
    ¬ ∀ n : ℕ, 88_783 < n → n ≤ 1_000_000 →
      let z := Real.log n
      (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3 := by
  intro h
  have h88788 := h 88788 (by norm_num) (by norm_num)
  simp only [] at h88788
  rw [primeCounting_88788] at h88788
  set z := Real.log 88788 with hzdef
  have hz11 : (11 : ℝ) ≤ z := log_lower
  have hzup : z ≤ 11.3945 := log_upper
  -- g(z) = 88788(z²+z+2) - 8596z³ is decreasing on [11, 11.3945]
  -- and g(11.3945) > 0, contradicting h88788.
  have hmono : (88788 : ℝ) * ((11.3945 : ℝ) ^ 2 + 11.3945 + 2)
        - 8596 * (11.3945 : ℝ) ^ 3
      ≤ 88788 * (z ^ 2 + z + 2) - 8596 * z ^ 3 := by
    have hprod : (0 : ℝ) ≤ (11.3945 - z) *
        (8596 * ((11.3945 : ℝ) ^ 2 + 11.3945 * z + z ^ 2)
          - 88788 * (11.3945 + z + 1)) := by
      apply mul_nonneg (by linarith)
      nlinarith [hz11, hzup]
    nlinarith [hprod]
  have hpos : (0 : ℝ) < 88788 * ((11.3945 : ℝ) ^ 2 + 11.3945 + 2)
      - 8596 * (11.3945 : ℝ) ^ 3 := by norm_num
  have hcast : ((88788 : ℕ) : ℝ) = 88788 := by norm_num
  rw [hcast] at h88788
  push_cast at h88788
  linarith [h88788, hmono, hpos]

#print axioms primeCounting_88788
#print axioms not_h1

end A342839
