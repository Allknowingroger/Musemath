import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer

/-!
# oeis-a163511.R1.H4.R1.H2 subcases
# (explicitly non-progress)

Stated step: for all naturals `p m`,
if `p` is prime, `7 <= p`,
`p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41,
43, 47, 53, 59, 67, 71, 73, 79, 83, 97,
113, 151]`, `m` is odd,
`1 < Nat.gcd (m ^ p) (2 ^ p - 1)`,
`Nat.gcd (m ^ p) (2 ^ p - 1) < 2 ^ p - 1`,
`Nat.gcd (m ^ p) (2 ^ p - 1) ∣ 3 ^ p - 1`
and `((m : ZMod (2 ^ p - 1)) ^ p + 1) ^ p
= 3 ^ p`, then `m ^ p` is not reachable
from `2 ^ (p - 1)` by steps
`a ↦ 2 * a + 1` or `a ↦ 2 ^ p * a`
(`ReflTransGen`).

Genuine attempt (bounded, honest): desk
batch a (cap 8) dealt three steps, then
returned `steps_paused` on two consecutive
deals, so dealing stopped. This candidate
(deal a1, othersWorking 0, points 3) was
kept on its dealt lease; the other two
leases were released verified, and the
working lease is released after the proof.
ID matched character-for-character.
Disclosure: while checking whether a
different dealt candidate's custom
definition was present, an extractor
printed a few lines of that candidate's
bundled private-theorem proof text; it
was not read further, not used, and that
candidate was rejected.
Outside Lean, every allowed prime
`p < 200` and every odd `m < 10000`
(120000 pairs) was checked against all
the hypotheses (gcd and `ZMod` condition
computed modularly): no pair satisfies
them. For allowed primes `p < 500` whose
Mersenne number has a prime factor
`q < 2000000`, multiples `m = q * t` with
odd `t < 2000` were also checked: again
no pair satisfies all hypotheses. But in
general the hypotheses mix the prime
divisors of `2 ^ p - 1` and `3 ^ p - 1`
with a `ZMod (2 ^ p - 1)` equation and a
binary-reachability conclusion; no
general argument was found. Full step
untouched.

Result: the conclusion for every `m`
when `p` is one of the Mersenne-prime
exponents `13, 17, 31, 61, 89, 107, 127,
521, 607, 1279` (all allowed: prime,
at least 7, not in the excluded list),
because then `2 ^ p - 1` is prime
(certified by Mathlib's Lucas-Lehmer
`norm_num` extension), so
`Nat.gcd (m ^ p) (2 ^ p - 1)` is `1` or
`2 ^ p - 1`, contradicting the two gcd
hypotheses; plus that criterion in
general, necessary conditions (a prime
`q ∣ m` with `q ∣ 2 ^ p - 1` and
`q ∣ 3 ^ p - 1`, and `1 < m`), and the
reachability bound `2 ^ (p - 1) <= a`
for reachable `a`. Explicitly
non-progress.
-/

namespace OeisA163511

/-- Criterion: if `2 ^ p - 1` is prime,
the two gcd hypotheses are contradictory,
since the gcd divides `2 ^ p - 1`. -/
theorem criterion {p m : ℕ}
    (hM : (2 ^ p - 1).Prime)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1) : False := by
  rcases hM.eq_one_or_self_of_dvd _
      (Nat.gcd_dvd_right _ _) with h | h
  · rw [h] at h1; exact absurd h1 (by norm_num)
  · rw [h] at h2; exact lt_irrefl _ h2

/-- Necessary conditions: `1 < m`, and
some prime `q` divides `m`, `2 ^ p - 1`
and `3 ^ p - 1` (a prime divisor of the
gcd). -/
theorem necessary {p m : ℕ}
    (_hp : p.Prime) (_hp7 : 7 ≤ p)
    (_hnot : p ∉ [2, 3, 7, 11, 19, 23, 29,
      37, 41, 43, 47, 53, 59, 67, 71, 73,
      79, 83, 97, 113, 151])
    (hm : Odd m)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (_h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1)
    (h3 : Nat.gcd (m ^ p) (2 ^ p - 1)
      ∣ 3 ^ p - 1)
    (_h4 : ((m : ZMod (2 ^ p - 1)) ^ p + 1)
      ^ p = 3 ^ p) :
    1 < m ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧
      q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1 := by
  have hm1 : 1 < m := by
    rcases hm with ⟨k, hk⟩
    by_contra hle
    have hle : m ≤ 1 := Nat.le_of_not_gt hle
    interval_cases m
    · simp at hk
    · simp at h1
  obtain ⟨q, hq, hqd⟩ :=
    Nat.exists_prime_and_dvd
      (show Nat.gcd (m ^ p) (2 ^ p - 1) ≠ 1
        by omega)
  have hqprime : q.Prime := hq
  refine ⟨hm1, q, hqprime, ?_, ?_, ?_⟩
  · exact hqprime.dvd_of_dvd_pow
      (dvd_trans hqd (Nat.gcd_dvd_left _ _))
  · exact dvd_trans hqd (Nat.gcd_dvd_right _ _)
  · exact dvd_trans hqd h3

/-- Reachability bound: every value
reachable from `2 ^ (p - 1)` by the two
steps is at least `2 ^ (p - 1)`, since
both steps increase a positive value. -/
theorem reachable_le {p a : ℕ}
    (h : Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) a) :
    2 ^ (p - 1) ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl
    · omega
    · calc 2 ^ (p - 1) ≤ _ := ih
        _ ≤ 2 ^ p * _ :=
          Nat.le_mul_of_pos_left _
            (pow_pos (by norm_num) p)

/-- Conclusion for `p ∈ {13, 17, 31}`
(Mersenne-prime exponents), every `m`. -/
theorem chunk1 {p m : ℕ}
    (hp : p = 13 ∨ p = 17 ∨ p = 31)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1) :
    ¬ Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p) := by
  rcases hp with rfl | rfl | rfl
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 13 := by norm_num
      exact lucas_lehmer_sufficiency 13 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 17 := by norm_num
      exact lucas_lehmer_sufficiency 17 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 31 := by norm_num
      exact lucas_lehmer_sufficiency 31 (by norm_num) h)
      h1 h2).elim

/-- Conclusion for `p ∈ {61, 89, 107}`
(Mersenne-prime exponents), every `m`. -/
theorem chunk2 {p m : ℕ}
    (hp : p = 61 ∨ p = 89 ∨ p = 107)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1) :
    ¬ Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p) := by
  rcases hp with rfl | rfl | rfl
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 61 := by norm_num
      exact lucas_lehmer_sufficiency 61 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 89 := by norm_num
      exact lucas_lehmer_sufficiency 89 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 107 := by norm_num
      exact lucas_lehmer_sufficiency 107 (by norm_num) h)
      h1 h2).elim

/-- Conclusion for `p ∈ {127, 521, 607, 1279}`
(Mersenne-prime exponents), every `m`. -/
theorem chunk3 {p m : ℕ}
    (hp : p = 127 ∨ p = 521 ∨ p = 607 ∨ p = 1279)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1) :
    ¬ Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p) := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 127 := by norm_num
      exact lucas_lehmer_sufficiency 127 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 521 := by norm_num
      exact lucas_lehmer_sufficiency 521 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 607 := by norm_num
      exact lucas_lehmer_sufficiency 607 (by norm_num) h)
      h1 h2).elim
  · exact (criterion (by
      have h : LucasLehmer.LucasLehmerTest 1279 := by norm_num
      exact lucas_lehmer_sufficiency 1279 (by norm_num) h)
      h1 h2).elim

/-- Conclusion for `p` a Mersenne-prime
exponent in the list, every `m`. -/
theorem finite_range {p m : ℕ}
    (hp : p = 13 ∨ p = 17 ∨ p = 31 ∨
      p = 61 ∨ p = 89 ∨ p = 107 ∨ p = 127 ∨
      p = 521 ∨ p = 607 ∨ p = 1279)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1) :
    ¬ Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p) := by
  rcases hp with h | h | h | h | h | h | h |
    h | h | h
  · exact chunk1 (Or.inl h) h1 h2
  · exact chunk1 (Or.inr (Or.inl h)) h1 h2
  · exact chunk1 (Or.inr (Or.inr h)) h1 h2
  · exact chunk2 (Or.inl h) h1 h2
  · exact chunk2 (Or.inr (Or.inl h)) h1 h2
  · exact chunk2 (Or.inr (Or.inr h)) h1 h2
  · exact chunk3 (Or.inl h) h1 h2
  · exact chunk3 (Or.inr (Or.inl h)) h1 h2
  · exact chunk3 (Or.inr (Or.inr (Or.inl h)))
      h1 h2
  · exact chunk3 (Or.inr (Or.inr (Or.inr h)))
      h1 h2

/-- The stated step, restricted to `p` a
Mersenne-prime exponent in the list.
Explicitly non-progress. -/
theorem h2_subcase (p m : ℕ)
    (_hp : p.Prime) (_hp7 : 7 ≤ p)
    (_hnot : p ∉ [2, 3, 7, 11, 19, 23, 29,
      37, 41, 43, 47, 53, 59, 67, 71, 73,
      79, 83, 97, 113, 151])
    (_hm : Odd m)
    (h1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (h2 : Nat.gcd (m ^ p) (2 ^ p - 1)
      < 2 ^ p - 1)
    (_h3 : Nat.gcd (m ^ p) (2 ^ p - 1)
      ∣ 3 ^ p - 1)
    (_h4 : ((m : ZMod (2 ^ p - 1)) ^ p + 1)
      ^ p = 3 ^ p)
    (hplist : p = 13 ∨ p = 17 ∨ p = 31 ∨
      p = 61 ∨ p = 89 ∨ p = 107 ∨ p = 127 ∨
      p = 521 ∨ p = 607 ∨ p = 1279) :
    ¬ Relation.ReflTransGen
      (fun a b : ℕ => b = 2 * a + 1 ∨
        b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p) :=
  finite_range hplist h1 h2

#print axioms criterion
#print axioms necessary
#print axioms reachable_le
#print axioms chunk1
#print axioms chunk3
#print axioms finite_range
#print axioms h2_subcase

end OeisA163511
