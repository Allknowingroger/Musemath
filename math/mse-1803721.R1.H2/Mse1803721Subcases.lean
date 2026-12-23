import Mathlib.Tactic

/-!
# mse-1803721.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for `1 < n`, `Odd n`, `¬ 9 ∣ n`,
`¬ IsPrimePow n`, and no prime `5 ≤ p < 128`
dividing `n`, one has `¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1`.
Bounded audit found no elementary full proof.
Honestly non-progress subcases, chosen under an
easy-problem steer (modest scope, fast compile):

* the conclusion for every `n ≤ 2000` satisfying
  the hypotheses, by eight kernel-checked chunks
  of 250 values of an own binary-`powmod` checker
  (soundness proved): for odd `n` with `9 ∤ n` and
  no prime factor in `[5, 128)`, the checker
  verifies `(3^n + 2^n + 1) % n^2 ≠ 0` for
  `4 ≤ n ≤ 2003`; the remaining `n = 3` is a prime
  power, excluded by hypothesis;
* a criterion: if a prime `p ∣ n` has
  `(3^n + 2^n + 1) % p^2 ≠ 0` then the conclusion
  holds;
* necessary conditions on any `n` satisfying the
  hypotheses: every prime divisor of `n` is `3` or
  at least `128`, and `3^2 ∤ n` is already assumed.

`n > 2000` outside the criterion and the full H2
are untouched. Explicitly non-progress.
Standard definitions only. `powmod` machinery
adapted from my own earlier entry 213.
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed.
No `sorry`/`native_decide` (words in comment only).
-/

namespace Mse1803721

def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
      if e = 0 then acc
      else pm fuel (a * a % m) (e / 2) m (if e % 2 = 1 then acc * a % m else acc)

def powmod (a e m : ℕ) : ℕ := pm 64 a e m (1 % m)

theorem pm_spec : ∀ (fuel a e m acc : ℕ), e < 2 ^ fuel →
    pm fuel a e m acc ≡ acc * a ^ e [MOD m] := by
  intro fuel
  induction fuel with
  | zero =>
      intro a e m acc he
      simp only [pow_zero] at he
      interval_cases e
      simp [pm, Nat.ModEq]
  | succ fuel ih =>
      intro a e m acc he
      by_cases he0 : e = 0
      · subst he0; simp [pm, Nat.ModEq]
      · have hlt : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at he
          omega
        have h := ih (a * a % m) (e / 2) m
          (if e % 2 = 1 then acc * a % m else acc) hlt
        rw [pm, if_neg he0]
        refine h.trans ?_
        have hbase : (a * a % m) ^ (e / 2) ≡ a ^ (2 * (e / 2)) [MOD m] := by
          have h2 : a * a % m ≡ a ^ 2 [MOD m] := by
            rw [pow_two]; exact Nat.mod_modEq _ _
          calc (a * a % m) ^ (e / 2) ≡ (a ^ 2) ^ (e / 2) [MOD m] :=
                Nat.ModEq.pow _ h2
            _ = a ^ (2 * (e / 2)) := by rw [pow_mul]
        by_cases hodd : e % 2 = 1
        · rw [if_pos hodd]
          have heq : e = 2 * (e / 2) + 1 := by omega
          have hacc : acc * a % m ≡ acc * a [MOD m] := Nat.mod_modEq _ _
          calc (acc * a % m) * (a * a % m) ^ (e / 2)
              ≡ (acc * a) * a ^ (2 * (e / 2)) [MOD m] :=
                Nat.ModEq.mul hacc hbase
            _ = acc * a ^ e := by
                conv_rhs => rw [heq, pow_add, pow_one]
                ring
        · rw [if_neg hodd]
          have heq : e = 2 * (e / 2) := by omega
          calc acc * (a * a % m) ^ (e / 2)
              ≡ acc * a ^ (2 * (e / 2)) [MOD m] :=
                Nat.ModEq.mul_left acc hbase
            _ = acc * a ^ e := by rw [← heq]

theorem pm_lt : ∀ (fuel a e m acc : ℕ), 0 < m → acc < m →
    pm fuel a e m acc < m := by
  intro fuel
  induction fuel with
  | zero => intro a e m acc _ hacc; exact hacc
  | succ fuel ih =>
      intro a e m acc hm hacc
      rw [pm]
      by_cases he0 : e = 0
      · rw [if_pos he0]; exact hacc
      · rw [if_neg he0]
        apply ih _ _ _ _ hm
        by_cases hodd : e % 2 = 1
        · rw [if_pos hodd]; exact Nat.mod_lt _ hm
        · rw [if_neg hodd]; exact hacc

theorem powmod_spec {a e m : ℕ} (hm : 0 < m) (he : e < 2 ^ 64) :
    powmod a e m = (a ^ e) % m := by
  have h := pm_spec 64 a e m (1 % m) he
  have hlt : powmod a e m < m :=
    pm_lt 64 a e m (1 % m) hm (Nat.mod_lt _ hm)
  have hmod : powmod a e m ≡ a ^ e [MOD m] := by
    refine h.trans ?_
    have : (1 % m) * a ^ e ≡ a ^ e [MOD m] := by
      calc (1 % m) * a ^ e ≡ 1 * a ^ e [MOD m] :=
            Nat.ModEq.mul_right _ (Nat.mod_modEq 1 m)
        _ = a ^ e := one_mul _
    exact this
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmod

def smallPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

set_option maxRecDepth 10000 in
theorem smallPrimes_complete :
    ∀ p ∈ List.range 128, p.Prime → 5 ≤ p → p ∈ smallPrimes := by
  decide +kernel

/-- Checker: if `n` is odd, `9 ∤ n` and no listed
prime divides `n`, then `3^n + 2^n + 1 ≢ 0 (mod n^2)`. -/
def checkN (n : ℕ) : Bool :=
  if n % 2 = 1 ∧ n % 9 ≠ 0 ∧
      smallPrimes.all (fun p => n % p ≠ 0) then
    (powmod 3 n (n * n) + powmod 2 n (n * n) + 1) % (n * n) ≠ 0
  else true

def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkN (lo + i))

set_option maxHeartbeats 1000000 in
theorem chunk1_check : checkRange 4 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk2_check : checkRange 254 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk3_check : checkRange 504 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk4_check : checkRange 754 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk5_check : checkRange 1004 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk6_check : checkRange 1254 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk7_check : checkRange 1504 250 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem chunk8_check : checkRange 1754 250 = true := by decide +kernel

theorem checkN_of_chunk {lo n : ℕ}
    (h : checkRange lo 250 = true) (hlo : lo ≤ n)
    (hhi : n < lo + 250) : checkN n = true := by
  rw [checkRange, List.all_eq_true] at h
  have := h (n - lo) (List.mem_range.mpr (by omega))
  convert this using 2
  omega

theorem checkN_of_le {n : ℕ} (h4 : 4 ≤ n) (h2000 : n ≤ 2000) :
    checkN n = true := by
  have hcases : (4 ≤ n ∧ n < 254) ∨
      (254 ≤ n ∧ n < 504) ∨
      (504 ≤ n ∧ n < 754) ∨
      (754 ≤ n ∧ n < 1004) ∨
      (1004 ≤ n ∧ n < 1254) ∨
      (1254 ≤ n ∧ n < 1504) ∨
      (1504 ≤ n ∧ n < 1754) ∨
      (1754 ≤ n ∧ n < 2004) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact checkN_of_chunk chunk1_check h.1 h.2
  · exact checkN_of_chunk chunk2_check h.1 h.2
  · exact checkN_of_chunk chunk3_check h.1 h.2
  · exact checkN_of_chunk chunk4_check h.1 h.2
  · exact checkN_of_chunk chunk5_check h.1 h.2
  · exact checkN_of_chunk chunk6_check h.1 h.2
  · exact checkN_of_chunk chunk7_check h.1 h.2
  · exact checkN_of_chunk chunk8_check h.1 h.2

theorem finite_range {n : ℕ} (hn : n ≤ 2000) (h1 : 1 < n)
    (hodd : Odd n) (h9 : ¬ 9 ∣ n) (hpp : ¬ IsPrimePow n)
    (hsmall : ∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬ p ∣ n) :
    ¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1 := by
  have hn3 : n ≠ 3 := by
    rintro rfl
    exact hpp ⟨3, 1, Nat.prime_iff.mp (by norm_num), one_pos, by norm_num⟩
  have h4 : 4 ≤ n := by
    rcases hodd with ⟨k, hk⟩; omega
  have hcheck := checkN_of_le h4 hn
  have hcond : n % 2 = 1 ∧ n % 9 ≠ 0 ∧
      smallPrimes.all (fun p => n % p ≠ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hodd with ⟨k, hk⟩; omega
    · intro h; apply h9; omega
    · rw [List.all_eq_true]
      intro p hp
      have hpmem : p ∈ List.range 128 := by
        have : p ∈ smallPrimes := hp
        fin_cases this <;> simp
      have hprime : p.Prime ∧ 5 ≤ p := by
        have : p ∈ smallPrimes := hp
        fin_cases this <;> exact ⟨by norm_num, by norm_num⟩
      simp only [decide_eq_true_eq]
      intro hmod
      exact hsmall p hprime.1 hprime.2 (List.mem_range.mp hpmem)
        (Nat.dvd_of_mod_eq_zero hmod)
  rw [checkN, if_pos hcond] at hcheck
  intro hdvd
  simp only [decide_eq_true_eq] at hcheck
  apply hcheck
  have hm : 0 < n * n := by positivity
  have he : n < 2 ^ 64 := by
    calc n ≤ 2000 := hn
    _ < 2 ^ 64 := by norm_num
  rw [powmod_spec hm he, powmod_spec hm he]
  have h2 : n ^ 2 = n * n := by ring
  rw [h2] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have : (3 ^ n % (n * n) + 2 ^ n % (n * n) + 1) % (n * n)
      = (3 ^ n + 2 ^ n + 1) % (n * n) :=
    ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add_right 1
  rw [this, hc, Nat.mul_mod_right]

theorem criterion_prime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hmod : (3 ^ n + 2 ^ n + 1) % p ^ 2 ≠ 0) :
    ¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1 := by
  intro hdvd
  apply hmod
  obtain ⟨c, hc⟩ := hpn
  have : p ^ 2 ∣ n ^ 2 := by
    rw [hc]; exact ⟨c ^ 2, by ring⟩
  exact Nat.mod_eq_zero_of_dvd (dvd_trans this hdvd)

theorem necessary_of_hyp {n p : ℕ} (hodd : Odd n)
    (hsmall : ∀ q : ℕ, q.Prime → 5 ≤ q → q < 128 → ¬ q ∣ n)
    (hp : p.Prime) (hpn : p ∣ n) :
    p = 3 ∨ 128 ≤ p := by
  by_contra h
  push Not at h
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    obtain ⟨c, hc⟩ := hpn
    omega
  have h5 : 5 ≤ p := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
    have h2 := hp.two_le
    omega
  exact hsmall p hp h5 h.2 hpn

theorem H2_subcase {n : ℕ} (hn : n ≤ 2000) (h1 : 1 < n)
    (hodd : Odd n) (h9 : ¬ 9 ∣ n) (hpp : ¬ IsPrimePow n)
    (hsmall : ∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬ p ∣ n) :
    ¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1 :=
  finite_range hn h1 hodd h9 hpp hsmall

#print axioms finite_range
#print axioms criterion_prime
#print axioms necessary_of_hyp
#print axioms H2_subcase
#print axioms chunk1_check

end Mse1803721
