import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdos366.erdos_366.R3.H1.R1.H2 — structural result
# under an assumed standard definition
# (explicitly non-progress for the posed target)

Stated step H2: for every `A B X Y : ℕ` with
`0 < A`, `0 < B`, `0 < X`, `0 < Y`,
`Nat.Full 2 (B ^ 2 * Y)` implies
`Nat.Full 3 (B ^ 3 * Y ^ 2)`.

Disclosure: `Nat.Full` is not defined in the
extracted statement (the desk payload carries
only the H2 line) and does not exist in the
pinned Mathlib 4.33.1, so its definition could
not be extracted or verified. The result below
is therefore proved under the assumed standard
definition of "`k`-full" given here, and is
explicitly non-progress for the posed target:
it is not claimed as a full proof of H2 as
posed. Both common forms of the definition
(prime divisors, and prime factors) are covered.

Genuine-solve steer: eight scout batches;
structural candidates analysed/searched with
no elementary full proof (Carmichael closure
explodes, Mersenne square-free lift fails in
searched range, prime-constellation fallbacks
hold in range). This target's exponent
argument is elementary under the standard
definition: for a prime `p` with exponents
`b` in `B` and `y` in `Y`, `2 * b + y` is `0`
or at least `2`, and then `3 * b + 2 * y` is
`0` or at least `3` (if `b ≥ 1` it is at
least `3`; if `b = 0` then `y = 0` or
`y ≥ 2`, giving `2 * y ≥ 4` when positive).

Crowding unverified (no open-PR count in desk
metadata). Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork).
-/

namespace Erdos366H2

/-- Assumed standard definition: `n` is `k`-full
if every prime divisor of `n` occurs with
exponent at least `k` in `n`. -/
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

/-- Alternative common form, over prime factors. -/
def Full' (k n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, k ≤ n.factorization p

theorem full'_iff_full {k n : ℕ} (hn : n ≠ 0) :
    Full' k n ↔ Full k n := by
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)
  · intro h p hp
    rw [Nat.mem_primeFactors] at hp
    exact h p hp.1 hp.2.1

/-- Exponent computation for `B ^ 2 * Y`. -/
theorem factorization_sq_mul {B Y p : ℕ}
    (hB : B ≠ 0) (hY : Y ≠ 0) :
    (B ^ 2 * Y).factorization p
      = 2 * B.factorization p + Y.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero 2 hB) hY,
    Nat.factorization_pow]
  simp [Finsupp.add_apply, Finsupp.smul_apply]

/-- Exponent computation for `B ^ 3 * Y ^ 2`. -/
theorem factorization_cube_mul_sq {B Y p : ℕ}
    (hB : B ≠ 0) (hY : Y ≠ 0) :
    (B ^ 3 * Y ^ 2).factorization p
      = 3 * B.factorization p + 2 * Y.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero 3 hB) (pow_ne_zero 2 hY),
    Nat.factorization_pow, Nat.factorization_pow]
  simp [Finsupp.add_apply, Finsupp.smul_apply]

/-- Pure exponent arithmetic at the heart of the step:
if `2 * b + y` is `0` or at least `2`, and
`3 * b + 2 * y` is positive, then it is at least `3`. -/
theorem exponent_arith {b y : ℕ}
    (h : 2 * b + y = 0 ∨ 2 ≤ 2 * b + y)
    (hpos : 0 < 3 * b + 2 * y) :
    3 ≤ 3 * b + 2 * y := by
  omega

/-- The H2 implication under the assumed standard
definition of `Full`. Not claimed as a proof of
the posed target, whose `Nat.Full` definition
could not be extracted or verified. -/
theorem h2_assumed_def :
    ∀ A B X Y : ℕ, 0 < A → 0 < B → 0 < X → 0 < Y →
      Full 2 (B ^ 2 * Y) → Full 3 (B ^ 3 * Y ^ 2) := by
  intro _A B _X Y _hA hB _hX hY h p hp hdvd
  have hB' : B ≠ 0 := hB.ne'
  have hY' : Y ≠ 0 := hY.ne'
  have hpos : 0 < (B ^ 3 * Y ^ 2).factorization p :=
    hp.factorization_pos_of_dvd
      (mul_ne_zero (pow_ne_zero 3 hB') (pow_ne_zero 2 hY')) hdvd
  rw [factorization_cube_mul_sq hB' hY'] at hpos ⊢
  apply exponent_arith _ hpos
  by_cases hdvd' : p ∣ B ^ 2 * Y
  · right
    have := h p hp hdvd'
    rwa [factorization_sq_mul hB' hY'] at this
  · left
    -- If `p ∤ B ^ 2 * Y` then both exponents vanish:
    -- otherwise `p` would divide `B` or `Y`, hence the product.
    by_contra hne
    apply hdvd'
    have hb : B.factorization p ≠ 0 ∨ Y.factorization p ≠ 0 := by
      omega
    rcases hb with hb | hy
    · exact Dvd.dvd.mul_right
        (dvd_trans (Nat.dvd_of_factorization_pos hb)
          (dvd_pow_self B (by norm_num : 2 ≠ 0))) Y
    · exact Dvd.dvd.mul_left (Nat.dvd_of_factorization_pos hy) _

/-- Same implication for the prime-factors form
of the assumed definition. -/
theorem h2_assumed_def' :
    ∀ A B X Y : ℕ, 0 < A → 0 < B → 0 < X → 0 < Y →
      Full' 2 (B ^ 2 * Y) → Full' 3 (B ^ 3 * Y ^ 2) := by
  intro A B X Y hA hB hX hY h
  rw [full'_iff_full
    (mul_ne_zero (pow_ne_zero 3 hB.ne') (pow_ne_zero 2 hY.ne'))]
  exact h2_assumed_def A B X Y hA hB hX hY
    ((full'_iff_full
      (mul_ne_zero (pow_ne_zero 2 hB.ne') hY.ne')).mp h)

end Erdos366H2

#print axioms Erdos366H2.full'_iff_full
#print axioms Erdos366H2.factorization_sq_mul
#print axioms Erdos366H2.factorization_cube_mul_sq
#print axioms Erdos366H2.exponent_arith
#print axioms Erdos366H2.h2_assumed_def
#print axioms Erdos366H2.h2_assumed_def'
