import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-!
Non-progress subcases for `space-needle-power-of-two`, under own
explicit definitions. The posed question — whether the catalogue's
one-line sequence ever hits a power of two (catalogue known:
undecided; expected no; first 100 million terms checked) — is
untouched. The shadow step studied here, `x ↦ x + oddPart x`, is
not claimed to be that sequence.
-/

namespace NeedleSubcases

/-- The odd part of `n`: `n` with all factors of two removed. -/
def oddPart (n : ℕ) : ℕ := ordCompl[2] n

theorem oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n :=
  Nat.ordCompl_pos 2 hn

theorem oddPart_dvd (n : ℕ) : oddPart n ∣ n :=
  Nat.ordCompl_dvd n 2

theorem oddPart_le (n : ℕ) : oddPart n ≤ n :=
  Nat.ordCompl_le n 2

theorem not_even_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ Even (oddPart n) := by
  intro h
  obtain ⟨r, hr⟩ := h
  exact Nat.not_dvd_ordCompl (p := 2) (by norm_num) hn ⟨r, by show oddPart n = 2 * r; omega⟩

theorem odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.not_even_iff_odd.mp (not_even_oddPart hn)

theorem oddPart_eq_self_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  unfold oddPart
  rw [Nat.ordCompl_eq_self_iff_zero_or_not_dvd n (by norm_num)]
  right
  exact fun h => by
    obtain ⟨k, hk⟩ := hn
    obtain ⟨j, hj⟩ := h
    omega

theorem oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n := by
  unfold oddPart
  rw [Nat.ordCompl_mul]
  have : ordCompl[2] 2 = 1 := by
    have h := Nat.ordCompl_self_pow (p := 2) (k := 1) (by norm_num)
    simpa using h
  rw [this, one_mul]

theorem oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b :=
  Nat.ordCompl_mul a b 2

theorem exists_pow_mul_oddPart (n : ℕ) :
    ∃ k : ℕ, n = 2 ^ k * oddPart n := by
  exact ⟨n.factorization 2, (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩

theorem oddPart_eq_one_iff {n : ℕ} (hn : n ≠ 0) :
    oddPart n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_pow_mul_oddPart n
    exact ⟨k, by rw [hk, h, mul_one]⟩
  · rintro ⟨k, rfl⟩
    unfold oddPart
    exact Nat.ordCompl_self_pow (p := 2) (by norm_num)

/-- The shadow step: add the odd part. -/
def step (x : ℕ) : ℕ := x + oddPart x

theorem step_gt {x : ℕ} (hx : x ≠ 0) : x < step x := by
  unfold step
  exact Nat.lt_add_of_pos_right (oddPart_pos hx)

theorem step_pos {x : ℕ} (hx : x ≠ 0) : step x ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le x) (step_gt hx))

/-- The odd part can only gain factors under the shadow step. -/
theorem oddPart_dvd_oddPart_step {x : ℕ} (hx : x ≠ 0) :
    oddPart x ∣ oddPart (step x) := by
  obtain ⟨k, hk⟩ := exists_pow_mul_oddPart x
  have hm : oddPart x ≠ 0 := Nat.pos_iff_ne_zero.mp (oddPart_pos hx)
  have hstep : step x = (2 ^ k + 1) * oddPart x := by
    unfold step
    nth_rewrite 1 [hk]
    ring
  rw [hstep, oddPart_mul, oddPart_eq_self_of_odd (odd_oddPart hx)]
  exact Dvd.intro_left _ rfl

theorem iterate_pos {x : ℕ} (hx : x ≠ 0) (n : ℕ) : step^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

theorem oddPart_dvd_oddPart_iterate {x : ℕ} (hx : x ≠ 0) (n : ℕ) :
    oddPart x ∣ oddPart (step^[n] x) := by
  induction n with
  | zero => exact dvd_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_trans ih (oddPart_dvd_oddPart_step (iterate_pos hx n))

/-- If the odd part exceeds one, the shadow sequence never hits a
power of two: a power of two has odd part one, but the initial odd
part divides every later odd part. -/
theorem iterate_ne_pow_two {x : ℕ} (hx : x ≠ 0) (h : 1 < oddPart x)
    (n : ℕ) (k : ℕ) : step^[n] x ≠ 2 ^ k := by
  intro heq
  have hpos : step^[n] x ≠ 0 := by
    rw [heq]
    positivity
  have h1 : oddPart (step^[n] x) = 1 :=
    (oddPart_eq_one_iff hpos).mpr ⟨k, heq⟩
  have hdvd := oddPart_dvd_oddPart_iterate hx n
  rw [h1] at hdvd
  exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)

theorem iterate_ge_add {x : ℕ} (hx : x ≠ 0) (n : ℕ) :
    x + n ≤ step^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hpos : step^[n] x ≠ 0 := by
      have : 0 < x + n := Nat.add_pos_left (Nat.pos_of_ne_zero hx) n
      omega
    have hstep := step_gt hpos
    omega

theorem oddPart_pow_two_mul_odd {k m : ℕ} (hm : Odd m) :
    oddPart (2 ^ k * m) = m := by
  rw [oddPart_mul, oddPart_eq_self_of_odd hm]
  have : oddPart (2 ^ k) = 1 := (oddPart_eq_one_iff (by positivity)).mpr ⟨k, rfl⟩
  rw [this, one_mul]

theorem scale_window (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem main_subcase :
    (∀ n k : ℕ, step^[n] 3 ≠ 2 ^ k) ∧
    (∀ n k : ℕ, step^[n] 100 ≠ 2 ^ k) := by
  constructor
  · intro n k
    apply iterate_ne_pow_two (by norm_num) _ n k
    rw [show oddPart 3 = 3 from oddPart_eq_self_of_odd (by decide)]
    norm_num
  · intro n k
    apply iterate_ne_pow_two (by norm_num) _ n k
    rw [show (100 : ℕ) = 2 ^ 2 * 25 by norm_num,
      oddPart_pow_two_mul_odd (by decide)]
    norm_num

#print axioms oddPart_pos
#print axioms odd_oddPart
#print axioms oddPart_eq_self_of_odd
#print axioms oddPart_two_mul
#print axioms exists_pow_mul_oddPart
#print axioms oddPart_eq_one_iff
#print axioms oddPart_dvd_oddPart_step
#print axioms oddPart_dvd_oddPart_iterate
#print axioms iterate_ne_pow_two
#print axioms iterate_ge_add
#print axioms oddPart_pow_two_mul_odd
#print axioms scale_window
#print axioms main_subcase

end NeedleSubcases
