import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# OeisA215926.conjecture_2.R1.H1.R1.H1.R2.H1 — FULL proof

Stated step H1: for odd `b ≥ 257` which is not a
prime power, a prime `r ∣ b` with
`¬ r ∣ σ 1 (b ^ 2 / r ^ (b ^ 2).factorization r) + 1`
and `σ 1 (b ^ 2) + 1 = 2 * b ^ 2`, every prime
`q > 2 ^ ((b ^ 2).log2 + 1)` satisfies `2 * b ^ 2 ≤ q`.

The hypotheses are contradictory, so the conclusion
is vacuous.  Write `b = r ^ e * m` with `r ∤ m`.
The quotient in the statement is `m ^ 2`, and
multiplicativity gives
`σ 1 (b ^ 2) = σ 1 (r ^ (2 * e)) * σ 1 (m ^ 2)`.
Since `σ 1 (r ^ (2 * e)) ≡ 1 [MOD r]`, the equation
`σ 1 (b ^ 2) + 1 = 2 * b ^ 2` forces
`r ∣ σ 1 (m ^ 2) + 1`, contradicting the hypothesis.

Genuine-solve steer: eight scout batches;
structural candidates analysed/searched with no
elementary full proof included the Möbius symmetric
pair target oeis-a081237.R2.H1, the asymmetric
van der Waerden step Green14.W_3_18.R2.H2
(monotone in steps of two, reducing to existence
at 298 and nonexistence at 300, a large
certificate), mo-496788.R1.H1 (prime divisor of
`σ`-type totient of a Mersenne number), and the
even-power Prouhet–Tarry–Escott step
wpc-prouhet-tarry-escott.R1.H2.R1.H3 (no disjoint
7-sets up to 22 for `m = 6`).  This target then
closed by the modulo-`r` contradiction above.

No `sorry`/`native_decide` (words in comment only).
-/

open scoped ArithmeticFunction.sigma

namespace A215926Conjecture2

/-- `σ 1 (r ^ k)` is `1` plus a multiple of `r`. -/
theorem sigma_one_prime_pow_eq_one_add_mul {r : ℕ} (hr : r.Prime) (k : ℕ) :
    ∃ t : ℕ, σ 1 (r ^ k) = 1 + r * t := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hr,
    Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range k, r ^ i, ?_⟩
  rw [Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

/-- The full stated step H1, by contradiction of the
hypotheses modulo `r`. -/
theorem h1 : ∀ b r : ℕ, Odd b → 257 ≤ b →
    (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p ^ e) →
    r.Prime → r ∣ b →
    ¬ r ∣ σ 1 (b ^ 2 / r ^ (b ^ 2).factorization r) + 1 →
    σ 1 (b ^ 2) + 1 = 2 * b ^ 2 →
    ∀ q : ℕ, q.Prime → 2 ^ ((b ^ 2).log2 + 1) < q →
    2 * b ^ 2 ≤ q := by
  intro b r _hodd hb257 _hnotpow hr hrb hnot heq q _hq _hqgt
  exfalso
  apply hnot
  have hb0 : b ≠ 0 := by omega
  set e := b.factorization r with he_def
  set m := ordCompl[r] b with hm_def
  have hb_eq : r ^ e * m = b := Nat.ordProj_mul_ordCompl_eq_self b r
  have hcop_rm : Nat.Coprime r m := Nat.coprime_ordCompl hr hb0
  have hcop : Nat.Coprime (r ^ (2 * e)) (m ^ 2) := Nat.Coprime.pow (2 * e) 2 hcop_rm
  have hfact : (b ^ 2).factorization r = 2 * e := by
    simp [Nat.factorization_pow, he_def]
  have hquot : b ^ 2 / r ^ (b ^ 2).factorization r = m ^ 2 := by
    rw [hfact, ← hb_eq]
    have h1 : (r ^ e * m) ^ 2 = r ^ (2 * e) * m ^ 2 := by ring
    rw [h1, Nat.mul_div_cancel_left _ (pow_pos hr.pos _)]
  rw [hquot]
  have hsig : σ 1 (b ^ 2) = σ 1 (r ^ (2 * e)) * σ 1 (m ^ 2) := by
    have h1 : b ^ 2 = r ^ (2 * e) * m ^ 2 := by
      rw [← hb_eq]; ring
    rw [h1, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  obtain ⟨t, ht⟩ := sigma_one_prime_pow_eq_one_add_mul hr (2 * e)
  have hdvd : r ∣ σ 1 (b ^ 2) + 1 := by
    rw [heq]
    exact Dvd.dvd.mul_left (dvd_pow hrb (by norm_num : 2 ≠ 0)) 2
  have hsplit : σ 1 (b ^ 2) + 1 = r * (t * σ 1 (m ^ 2)) + (σ 1 (m ^ 2) + 1) := by
    rw [hsig, ht]; ring
  rw [hsplit] at hdvd
  exact (Nat.dvd_add_right (Nat.dvd_mul_right r _)).mp hdvd

end A215926Conjecture2

#print axioms A215926Conjecture2.sigma_one_prime_pow_eq_one_add_mul
#print axioms A215926Conjecture2.h1
