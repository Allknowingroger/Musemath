import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-!
# oeis-a321576.R3.H1 — non-Wieferich subcase (explicitly non-progress)

Stated step H1: for prime `p`, no `x : ZMod (2 ^ p - 1)` satisfies
`x ^ p = 2`.

This file proves the subcase of non-Wieferich primes, and in particular
all primes `p ≤ 1000`.  The key point: if `x ^ p = 2` modulo
`M = 2 ^ p - 1` with `p` an odd prime, then every prime divisor `q` of
`M` satisfies `q ≡ 1 [MOD 2 * p ^ 2]`.  Indeed the order of `2` modulo
`q` is `p`, so `2 * p ∣ q - 1`, say `q = 2 * k * p + 1`; reducing
`x ^ p = 2` modulo `q` and raising to `2 * k` gives `2 ^ (2 * k) = 1`
modulo `q`, so `p ∣ k`.  Hence `M ≡ 1 [MOD 2 * p ^ 2]`, i.e.
`2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`, the Wieferich condition.

Wieferich primes (1093 and 3511 are the known examples) are not
covered; the full H1 is untouched.  This is explicitly non-progress.
-/

namespace A321576

/-- Every prime divisor of `2 ^ p - 1` is `1` modulo `2 * p ^ 2`,
provided some `x` satisfies `x ^ p = 2` modulo `2 ^ p - 1`
(`p` an odd prime). -/
theorem prime_dvd_mersenne_modEq {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hqM : q ∣ 2 ^ p - 1)
    (x : ZMod (2 ^ p - 1)) (hx : x ^ p = 2) :
    q ≡ 1 [MOD 2 * p ^ 2] := by
  have hppos : 0 < p := hp.pos
  have hMpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hppos.ne' 2
    omega
  -- `q` is odd, since it divides the odd number `2 ^ p - 1`.
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ p - 1) := by
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have hev : Even (2 ^ p) := ⟨2 ^ (p - 1), by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega⟩
      obtain ⟨t, ht⟩ := hev
      exact ⟨t - 1, by omega⟩
    obtain ⟨t, ht⟩ := hqM
    obtain ⟨s, hs⟩ := hodd
    omega
  haveI : Fact q.Prime := ⟨hq⟩
  -- Reduce `x ^ p = 2` modulo `q`.
  set y : ZMod q := ZMod.castHom hqM (ZMod q) x with hy
  have hyp : y ^ p = 2 := by
    rw [hy, ← map_pow, hx, map_ofNat]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by push_cast; exact h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hyne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow hppos.ne'] at hyp
    exact h2ne hyp.symm
  -- `2 ^ p = 1` in `ZMod q`.
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h1 : ((2 ^ p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff]
      have h2 : 2 ^ p = (2 ^ p - 1) + 1 := by
        have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
        omega
      rw [h2]
      simpa using (Nat.modEq_zero_iff_dvd.mpr hqM).add_right 1
    push_cast at h1
    exact h1
  -- The order of `2` in `ZMod q` is exactly `p`.
  have hord : orderOf (2 : ZMod q) = p := by
    have hdvd : orderOf (2 : ZMod q) ∣ p :=
      orderOf_dvd_iff_pow_eq_one.mpr h2p
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exfalso
      have h21 : (2 : ZMod q) = 1 := by
        have := pow_orderOf_eq_one (2 : ZMod q)
        rw [h, pow_one] at this
        exact this
      have hmod : (2 : ℕ) ≡ 1 [MOD q] := by
        have h' : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
          push_cast
          exact h21
        exact (ZMod.natCast_eq_natCast_iff 2 1 q).mp h'
      have : q ∣ 1 := by
        have h'' := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp hmod.symm
        simpa using h''
      exact hq.not_dvd_one this
    · exact h
  -- Hence `p ∣ q - 1`, and `2 ∣ q - 1`, so `2 * p ∣ q - 1`.
  have hp_dvd : p ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h2ne)
  have h2_dvd : 2 ∣ q - 1 := by
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    obtain ⟨t, ht⟩ := hqodd
    exact ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_primes Nat.prime_two hp]
    exact fun h => hp2 h.symm
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  -- Raising `y ^ p = 2` to `2 * k` gives `2 ^ (2 * k) = 1` in `ZMod q`.
  have h2k : (2 : ZMod q) ^ (2 * k) = 1 := by
    have h1 : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hyne
    rw [hk] at h1
    have h2 : y ^ (2 * p * k) = (y ^ p) ^ (2 * k) := by
      rw [← pow_mul]
      ring_nf
    rw [h2, hyp] at h1
    exact h1
  have hp_dvd_2k : p ∣ 2 * k := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr h2k
  have hp_dvd_k : p ∣ k := by
    rcases (hp.dvd_mul.mp hp_dvd_2k) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
    · exact h
  obtain ⟨t, ht⟩ := hp_dvd_k
  -- Therefore `q = 2 * p ^ 2 * t + 1`.
  have hq_eq : q = 2 * p ^ 2 * t + 1 := by
    have hqpos : 0 < q := hq.pos
    rw [ht] at hk
    have hk' : q - 1 = 2 * p ^ 2 * t := by rw [hk]; ring
    omega
  rw [hq_eq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (Dvd.intro t rfl)).add_right 1

/-- Non-Wieferich subcase: if `p` is an odd prime with
`¬ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`, then no `x : ZMod (2 ^ p - 1)`
satisfies `x ^ p = 2`. -/
theorem h1_non_wieferich {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hW : ¬ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]) (x : ZMod (2 ^ p - 1)) :
    x ^ p ≠ 2 := by
  intro hx
  apply hW
  have hMne : 2 ^ p - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.pos.ne' 2
    omega
  -- `M ≡ 1 [MOD 2 * p ^ 2]`, via its prime factorisation.
  have hMmod : 2 ^ p - 1 ≡ 1 [MOD 2 * p ^ 2] := by
    have hprod : 2 ^ p - 1 = ∏ q ∈ (2 ^ p - 1).primeFactors, q ^ (2 ^ p - 1).factorization q :=
      Nat.prod_primeFactors_pow_factorization hMne
    have hcast : (((2 ^ p - 1 : ℕ)) : ZMod (2 * p ^ 2)) = 1 := by
      rw [hprod]
      push_cast
      rw [Finset.prod_eq_one]
      intro q hqmem
      rw [Nat.mem_primeFactors] at hqmem
      obtain ⟨hqprime, hqdvd, -⟩ := hqmem
      have hqmod : q ≡ 1 [MOD 2 * p ^ 2] :=
        prime_dvd_mersenne_modEq hp hp2 hqprime hqdvd x hx
      have hqcast : ((q : ℕ) : ZMod (2 * p ^ 2)) = 1 := by
        have h' : ((q : ℕ) : ZMod (2 * p ^ 2)) = ((1 : ℕ) : ZMod (2 * p ^ 2)) :=
          (ZMod.natCast_eq_natCast_iff q 1 (2 * p ^ 2)).mpr hqmod
        push_cast at h'
        exact h'
      rw [hqcast, one_pow]
    have h' : (((2 ^ p - 1 : ℕ)) : ZMod (2 * p ^ 2)) = ((1 : ℕ) : ZMod (2 * p ^ 2)) := by
      push_cast
      exact hcast
    exact (ZMod.natCast_eq_natCast_iff (2 ^ p - 1) 1 (2 * p ^ 2)).mp h'
  -- Divide by `2`: `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`.
  have hdvd : 2 * p ^ 2 ∣ 2 ^ p - 2 := by
    have h1 : 1 ≤ 2 ^ p - 1 := Nat.one_le_iff_ne_zero.mpr hMne
    have h2 := (Nat.modEq_iff_dvd' h1).mp hMmod.symm
    have h3 : 2 ^ p - 1 - 1 = 2 ^ p - 2 := by omega
    rwa [h3] at h2
  have hfact : 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    have h1 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    omega
  rw [hfact] at hdvd
  have hdvd' : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨t, by linarith [ht]⟩
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  exact ((Nat.modEq_iff_dvd' h1).mpr hdvd').symm

/-- The case `p = 2`, by finite check. -/
theorem h1_two (x : ZMod (2 ^ 2 - 1)) : x ^ 2 ≠ 2 := by
  have h : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide
  exact h x


/-- Trial division: test divisors `d, d+1, …` while `d * d ≤ p`,
with `fuel` bounding the number of steps (as in entry 199). -/
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > p then true else if p % d == 0 then false else trial p (d + 1) fuel

/-- Own primality test by trial division up to `√p`. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p 2 p

/-- Completeness of the trial-division primality test. -/
theorem trial_true_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → trial p d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ fuel ih =>
    intro d hd
    simp only [trial]
    by_cases hdd : d * d > p
    · rw [if_pos hdd]
    · rw [if_neg hdd]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      have hmod : ¬ (p % d == 0) := by
        simp only [beq_iff_eq]
        exact fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
      rw [if_neg hmod]
      exact ih (d + 1) (by omega)

theorem isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, trial_true_of_prime hp p 2 le_rfl⟩

/-- Kernel-checked table: every prime `p ≤ 1000` is `2` or
non-Wieferich. -/
theorem non_wieferich_le_1000 :
    (List.range 1001).all (fun p =>
      !isPrimeBool p || p == 2 || !(2 ^ (p - 1) % (p ^ 2) == 1)) = true := by
  decide +kernel

/-- Finite range: H1 holds for every prime `p ≤ 1000`. -/
theorem h1_le_1000 {p : ℕ} (hp : p.Prime) (hp1000 : p ≤ 1000)
    (x : ZMod (2 ^ p - 1)) : x ^ p ≠ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact h1_two x
  have hmem : p ∈ List.range 1001 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp non_wieferich_le_1000 p hmem
  rw [isPrimeBool_of_prime hp] at hall
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with h | h
  · exact absurd h hp2
  · apply h1_non_wieferich hp hp2 _ x
    intro hmod
    rw [Nat.ModEq] at hmod
    have hlt : 1 % p ^ 2 = 1 := Nat.mod_eq_of_lt (by
      have h2 : 2 ≤ p := hp.two_le
      nlinarith)
    rw [hmod, hlt] at h
    simp at h

#print axioms prime_dvd_mersenne_modEq
#print axioms h1_non_wieferich
#print axioms h1_two
#print axioms non_wieferich_le_1000
#print axioms h1_le_1000

end A321576
