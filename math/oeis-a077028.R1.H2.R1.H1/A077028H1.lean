import Mathlib.Tactic

/-!
# oeis-a077028.R1.H2.R1.H1 — full proof

Stated step H1: for `n ∉ {0, 1, 6, 30, 54}` with `999 < n ≤ 1499`,
there exists `k ≤ n` such that `k * (n - k) + 1` is prime.

This is a finite statement.  For every `n` in the range some
`k < 61` (hence `k ≤ n`) already works; this is checked in the
kernel over five chunks of the range, with an own trial-division
primality test proved sound below.  Definitions are standard
(`Nat.Prime`); there are no custom definitions besides H1 itself.
-/

namespace A077028

/-- Trial division: `trial p d fuel` checks no divisor of `p` in
`[d, √p]`, examining at most `fuel` candidates. -/
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if d * d > p then true
      else if p % d == 0 then false
      else trial p (d + 1) fuel

/-- Own primality test by trial division up to `√p`. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p 2 p

/-- Soundness of trial division: a successful run rules out every
divisor `m` of `p` with `d ≤ m ≤ √p` that the run examined. -/
theorem trial_sound {p : ℕ} : ∀ (fuel d m : ℕ),
    trial p d fuel = true → d ≤ m → m ≤ Nat.sqrt p →
    m < d + fuel → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
      intro d m _ hdm _ hlt
      omega
  | succ fuel ih =>
      intro d m h hdm hsqrt hlt
      simp only [trial] at h
      by_cases hdd : d * d > p
      · have hm2 : m * m ≤ p := Nat.le_sqrt.mp hsqrt
        have hle : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · by_cases hmod : p % d == 0
        · rw [if_neg hdd, if_pos hmod] at h
          exact absurd h (by decide)
        · rw [if_neg hdd, if_neg hmod] at h
          rcases eq_or_lt_of_le hdm with rfl | hlt'
          · intro hdvd
            apply hmod
            simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
          · exact ih (d + 1) m h (by omega) hsqrt (by omega)

/-- Soundness of the trial-division primality test. -/
theorem prime_of_isPrimeBool {p : ℕ} (h : isPrimeBool p = true) :
    p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm2 hsqrt => ?_⟩
  have hle : Nat.sqrt p ≤ p := Nat.sqrt_le_self p
  exact trial_sound p 2 m h.2 hm2 hsqrt (by omega)

/-- Checker for one `n`: some `k < 61` makes `k * (n - k) + 1`
prime (by the trial-division test). -/
def checkN (n : ℕ) : Bool :=
  (List.range 61).any (fun k => isPrimeBool (k * (n - k) + 1))

set_option maxRecDepth 1000000 in
/-- Kernel-checked range `1000 ≤ n < 1100`. -/
theorem check_chunk1 : (List.range' 1000 100).all checkN = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- Kernel-checked range `1100 ≤ n < 1200`. -/
theorem check_chunk2 : (List.range' 1100 100).all checkN = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- Kernel-checked range `1200 ≤ n < 1300`. -/
theorem check_chunk3 : (List.range' 1200 100).all checkN = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- Kernel-checked range `1300 ≤ n < 1400`. -/
theorem check_chunk4 : (List.range' 1300 100).all checkN = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- Kernel-checked range `1400 ≤ n ≤ 1499`. -/
theorem check_chunk5 : (List.range' 1400 100).all checkN = true := by
  decide +kernel

/-- Full H1: for `n ∉ {0, 1, 6, 30, 54}` with `999 < n ≤ 1499`,
some `k ≤ n` has `k * (n - k) + 1` prime. -/
theorem h1 : ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 →
    999 < n → n ≤ 1499 →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  intro n _ _ _ _ _ hn1 hn2
  have hcheck : checkN n = true := by
    have hmem : ∀ (lo len : ℕ), lo ≤ n → n < lo + len →
        (List.range' lo len).all checkN = true → checkN n = true := by
      intro lo len hlo hhi hall
      exact List.all_eq_true.mp hall n
        (List.mem_range'.mpr ⟨n - lo, by omega, by omega⟩)
    by_cases h : n < 1100
    · exact hmem 1000 100 (by omega) (by omega) check_chunk1
    · by_cases h' : n < 1200
      · exact hmem 1100 100 (by omega) (by omega) check_chunk2
      · by_cases h'' : n < 1300
        · exact hmem 1200 100 (by omega) (by omega) check_chunk3
        · by_cases h''' : n < 1400
          · exact hmem 1300 100 (by omega) (by omega) check_chunk4
          · exact hmem 1400 100 (by omega) (by omega) check_chunk5
  rw [checkN, List.any_eq_true] at hcheck
  obtain ⟨k, hk_mem, hk_prime⟩ := hcheck
  have hk61 : k < 61 := List.mem_range.mp hk_mem
  exact ⟨k, by omega, prime_of_isPrimeBool hk_prime⟩

#print axioms prime_of_isPrimeBool
#print axioms check_chunk1
#print axioms h1

end A077028
