import Mathlib.Tactic

/-!
# oeis-a235712.R1.H1 — finite-range subcase (explicitly non-progress)

Stated step H1: for prime `q` with `7 ≤ q` and `q % 5 = 1`, there
exists a prime `p < q` such that `2 ^ p + 1` is not a square in
`ZMod q`.

This file proves an honestly non-progress subcase: the conclusion
for every such prime `q ≤ 20000`.  The witness `p` is always one
of `5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43` (in fact
`p ≤ 29` suffices in this range), certified by the Euler
criterion `(2 ^ p + 1) ^ ((q - 1) / 2) ≡ -1 [MOD q]`, checked in
the kernel over two chunks of the range, with an own
trial-division primality test (completeness proved) to recognise
the primes `q` in the range.

Primes `q > 20000` and the full H1 are untouched.  This is
explicitly non-progress.
-/

namespace A235712

/-- Euler criterion, one direction: if `a ^ ((q - 1) / 2) ≡ -1`
modulo a prime `q > 2`, then `a` is not a square in `ZMod q`. -/
theorem not_isSquare_of_pow_mod_eq {q a : ℕ} (hq : q.Prime)
    (hq2 : 2 < q) (h : a ^ ((q - 1) / 2) % q = q - 1) :
    ¬ IsSquare ((a : ℕ) : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < q) := ⟨hq2⟩
  rintro ⟨y, hy⟩
  -- The Euler power of `a` in `ZMod q` equals `-1`.
  have hcast : ((a : ℕ) : ZMod q) ^ ((q - 1) / 2) = -1 := by
    have hmod : a ^ ((q - 1) / 2) ≡ q - 1 [MOD q] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt (by omega)]
    have h1 : ((a ^ ((q - 1) / 2) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [Nat.cast_pow] at h1
    rw [h1, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  -- But a square raised to `(q - 1) / 2` is `0` or `1`, never `-1`.
  by_cases hy0 : y = 0
  · subst hy0
    rw [mul_zero] at hy
    rw [hy, zero_pow (by omega : (q - 1) / 2 ≠ 0)] at hcast
    exact one_ne_zero (neg_eq_zero.mp hcast.symm)
  · have hodd : 2 * ((q - 1) / 2) = q - 1 := by
      have hqodd : q % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hq with h2 | hodd
        · omega
        · exact hodd
      omega
    have hsq : ((a : ℕ) : ZMod q) ^ ((q - 1) / 2) = 1 := by
      rw [hy, mul_pow, ← pow_add]
      have hee : (q - 1) / 2 + (q - 1) / 2 = q - 1 := by omega
      rw [hee]
      exact ZMod.pow_card_sub_one_eq_one hy0
    rw [hsq] at hcast
    exact ZMod.neg_one_ne_one hcast.symm

/-- Trial division: `trial p d fuel` checks no divisor of `p` in
`[d, √p]`. -/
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

/-- Witness primes tried for each `q` in the finite range. -/
def witnesses : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

/-- Checker for one `q`: either `q` is not a prime `≥ 7` with
`q % 5 = 1`, or some witness prime `p < q` satisfies the Euler
criterion `(2 ^ p + 1) ^ ((q - 1) / 2) % q = q - 1`. -/
def checkQ (q : ℕ) : Bool :=
  !(isPrimeBool q && decide (q % 5 = 1) && decide (7 ≤ q)) ||
  witnesses.any (fun p =>
    decide (p < q) && ((2 ^ p + 1) ^ ((q - 1) / 2) % q == q - 1))

set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `q ≤ 10000`. -/
theorem check_chunk1 : (List.range' 0 10001).all checkQ = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `10001 ≤ q ≤ 20000`. -/
theorem check_chunk2 : (List.range' 10001 10000).all checkQ = true := by
  decide +kernel

/-- Finite-range subcase: H1 holds for every prime `q ≤ 20000`
with `7 ≤ q` and `q % 5 = 1`.  Explicitly non-progress: primes
`q > 20000` and the full H1 are untouched. -/
theorem h1_le_20000 {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hq5 : q % 5 = 1) (hq20000 : q ≤ 20000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p + 1 : ℕ) : ZMod q) := by
  have hcheck : checkQ q = true := by
    have hmem : ∀ (lo len : ℕ), lo ≤ q → q < lo + len →
        (List.range' lo len).all checkQ = true → checkQ q = true := by
      intro lo len hlo hhi hall
      exact List.all_eq_true.mp hall q
        (List.mem_range'.mpr ⟨q - lo, by omega, by omega⟩)
    by_cases hqle : q ≤ 10000
    · exact hmem 0 10001 (by omega) (by omega) check_chunk1
    · exact hmem 10001 10000 (by omega) (by omega) check_chunk2
  rw [checkQ, isPrimeBool_of_prime hq] at hcheck
  simp [hq5, hq7] at hcheck
  obtain ⟨p, hp_mem, hp_lt, hp_euler⟩ := hcheck
  have hp_prime : p.Prime := by
    fin_cases hp_mem <;> norm_num
  exact ⟨p, hp_prime, hp_lt,
    not_isSquare_of_pow_mod_eq hq (by omega) hp_euler⟩

#print axioms not_isSquare_of_pow_mod_eq
#print axioms check_chunk1
#print axioms h1_le_20000

end A235712
