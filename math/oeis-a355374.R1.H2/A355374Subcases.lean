import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# A355374 step H2: subcases (explicitly non-progress)

H2 asks for a threshold `K` such that for all `k ≥ K`,
`π(4^k) ≤ (2k+1) * #{primes p ≤ 4^k : binary digit sum of p = k}`.
This file does **not** prove H2 and claims no progress.  It proves:
the digit-sum partition of the primes `≤ 4^k` over digit sums
`1, …, 2k+1`; that some digit-sum class therefore satisfies the
H2-shaped inequality (pigeonhole, not necessarily the class `j = k`);
a sufficient maximality condition on the class `j = k`; monotonicity
and subset bounds; and exact counts verifying the H2 inequality for
`k ≤ 4` by kernel `decide` (no `native_decide`).
-/

namespace A355374Subcases

/-- Number of primes `p ≤ 4^k`. -/
def piCount (k : ℕ) : ℕ :=
  ((Finset.Icc 1 (4 ^ k)).filter Nat.Prime).card

/-- Number of primes `p ≤ 4^k` with binary digit sum exactly `j`. -/
def digitCountAt (k j : ℕ) : ℕ :=
  ((Finset.Icc 1 (4 ^ k)).filter
    (fun p => Nat.Prime p ∧ (Nat.digits 2 p).sum = j)).card

/-- The right-hand count in H2: digit sum exactly `k`. -/
def digitCount (k : ℕ) : ℕ := digitCountAt k k

theorem digit_sum_pos {p : ℕ} (hp : 0 < p) : 0 < (Nat.digits 2 p).sum := by
  have hne : Nat.digits 2 p ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have hlast : (Nat.digits 2 p).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 (Nat.pos_iff_ne_zero.mp hp)
  have hmem : (Nat.digits 2 p).getLast hne ∈ Nat.digits 2 p := List.getLast_mem hne
  have hle : (Nat.digits 2 p).getLast hne ≤ (Nat.digits 2 p).sum := by
    exact List.single_le_sum (fun i _ => Nat.zero_le i) _ hmem
  omega

theorem digit_sum_le {p k : ℕ} (hp : p ≤ 4 ^ k) :
    (Nat.digits 2 p).sum ≤ 2 * k + 1 := by
  have hsum : (Nat.digits 2 p).sum ≤ (Nat.digits 2 p).length := by
    have h := List.sum_le_card_nsmul (Nat.digits 2 p) 1 (fun d hd => by
      have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
      omega)
    simpa using h
  have hlen : (Nat.digits 2 p).length ≤ 2 * k + 1 := by
    rw [Nat.digits_length_le_iff (by norm_num : 1 < 2)]
    have h1 : (4 : ℕ) ^ k = 2 ^ (2 * k) := (pow_mul 2 2 k).symm
    have h2 : (2 : ℕ) ^ (2 * k) < 2 ^ (2 * k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  omega

theorem piCount_eq_sum_digitCountAt (k : ℕ) :
    piCount k = ∑ j ∈ Finset.Icc 1 (2 * k + 1), digitCountAt k j := by
  unfold piCount digitCountAt
  rw [Finset.card_eq_sum_card_fiberwise (s := (Finset.Icc 1 (4 ^ k)).filter Nat.Prime)
    (t := Finset.Icc 1 (2 * k + 1)) (f := fun p => (Nat.digits 2 p).sum)]
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨digit_sum_pos (by omega), digit_sum_le hp.1.2⟩

theorem exists_digitCountAt_ge (k : ℕ) :
    ∃ j ∈ Finset.Icc 1 (2 * k + 1),
      piCount k ≤ (2 * k + 1) * digitCountAt k j := by
  by_contra h
  push Not at h
  have hsum : ∑ j ∈ Finset.Icc 1 (2 * k + 1), (2 * k + 1) * digitCountAt k j
      < ∑ _j ∈ Finset.Icc 1 (2 * k + 1), piCount k := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact le_of_lt (h j hj)
    · exact ⟨1, by simp, h 1 (by simp)⟩
  rw [← Finset.mul_sum, ← piCount_eq_sum_digitCountAt] at hsum
  simp [Finset.sum_const, Nat.card_Icc] at hsum

theorem h2_of_digitCount_maximal {k : ℕ}
    (hmax : ∀ j ∈ Finset.Icc 1 (2 * k + 1), digitCountAt k j ≤ digitCount k) :
    piCount k ≤ (2 * k + 1) * digitCount k := by
  rw [piCount_eq_sum_digitCountAt]
  calc ∑ j ∈ Finset.Icc 1 (2 * k + 1), digitCountAt k j
      ≤ ∑ _j ∈ Finset.Icc 1 (2 * k + 1), digitCount k :=
        Finset.sum_le_sum hmax
    _ = (2 * k + 1) * digitCount k := by
        simp [Finset.sum_const, Nat.card_Icc, mul_comm]

theorem digitCount_le_piCount (k : ℕ) : digitCount k ≤ piCount k := by
  unfold digitCount digitCountAt piCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

theorem piCount_mono {k l : ℕ} (h : k ≤ l) : piCount k ≤ piCount l := by
  unfold piCount
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  apply Finset.Icc_subset_Icc_right
  exact Nat.pow_le_pow_right (by norm_num) h

theorem piCount_le (k : ℕ) : piCount k ≤ 4 ^ k := by
  unfold piCount
  calc ((Finset.Icc 1 (4 ^ k)).filter Nat.Prime).card
      ≤ (Finset.Icc 1 (4 ^ k)).card := Finset.card_filter_le _ _
    _ = 4 ^ k := by simp [Nat.card_Icc]

set_option maxRecDepth 100000 in
theorem counts_zero : piCount 0 = 0 ∧ digitCount 0 = 0 := by decide

set_option maxRecDepth 100000 in
theorem counts_one : piCount 1 = 2 ∧ digitCount 1 = 1 := by decide

set_option maxRecDepth 100000 in
theorem counts_two : piCount 2 = 6 ∧ digitCount 2 = 2 := by decide

set_option maxRecDepth 100000 in
theorem counts_three : piCount 3 = 18 ∧ digitCount 3 = 6 := by decide

set_option maxRecDepth 100000 in
theorem counts_four : piCount 4 = 54 ∧ digitCount 4 = 13 := by decide

theorem h2_small {k : ℕ} (hk : k ≤ 4) :
    piCount k ≤ (2 * k + 1) * digitCount k := by
  interval_cases k <;>
    norm_num [counts_zero, counts_one, counts_two, counts_three, counts_four]

end A355374Subcases

#print axioms A355374Subcases.digit_sum_pos
#print axioms A355374Subcases.digit_sum_le
#print axioms A355374Subcases.piCount_eq_sum_digitCountAt
#print axioms A355374Subcases.exists_digitCountAt_ge
#print axioms A355374Subcases.h2_of_digitCount_maximal
#print axioms A355374Subcases.digitCount_le_piCount
#print axioms A355374Subcases.piCount_mono
#print axioms A355374Subcases.piCount_le
#print axioms A355374Subcases.counts_four
#print axioms A355374Subcases.h2_small
