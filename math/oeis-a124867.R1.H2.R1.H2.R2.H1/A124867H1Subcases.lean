import Mathlib.Tactic

/-!
# oeis-a124867.R1.H2.R1.H2.R2.H1 subcases
# (explicitly non-progress)

Stated step: for every `m >= 583`, if `m`
is not prime, then there are primes `p, q`
with `p + q = 2 * m`.

Genuine attempt (bounded, honest): fresh
scout batch a dealt six steps (cap 8)
before two consecutive `steps_paused`
errors stopped dealing. This candidate
(deal a5, othersWorking 0, points 4) was
kept on its dealt lease; the other five
leases were released, each verified
ok=True. ID matched character-for-
character. The conclusion is a Goldbach
partition of the even number `2 * m`
with midpoint `m` composite. Outside
Lean, every composite `m` with
`583 <= m <= 100000` (89932 values) has
such a pair by sieve, worst prime
distance from the midpoint 720 (at
m = 68707); no counterexample. A general
proof is Goldbach-strength and not
available in Mathlib. Full step untouched.

Result: conclusion for `583 <= m < 2583`,
eight chunks of 250 by `interval_cases`,
plus a partition criterion and necessary
conditions. Explicitly non-progress.
-/

namespace A124867

/-- Partition criterion. -/
theorem criterion {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hsum : p + q = 2 * m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m :=
  ⟨p, q, hp, hq, hsum⟩

/-- Necessary conditions: neither prime
is 2, both are odd, and the midpoint
lies between them. -/
theorem necessary {m p q : ℕ}
    (hm : 583 ≤ m) (hp : p.Prime)
    (hq : q.Prime) (hsum : p + q = 2 * m) :
    p ≠ 2 ∧ q ≠ 2 ∧ Odd p ∧ Odd q ∧
      ((p ≤ m ∧ m ≤ q) ∨
        (q ≤ m ∧ m ≤ p)) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : q = 2 * (m - 1) := by omega
    have hq2 : 2 = q :=
      (Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hq).mp ⟨m - 1, this⟩
    omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : p = 2 * (m - 1) := by omega
    have hp2' : 2 = p :=
      (Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hp).mp ⟨m - 1, this⟩
    omega
  refine ⟨hp2, hq2,
    Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp2),
    Nat.odd_iff.mpr ((hq.eq_two_or_odd).resolve_left hq2), ?_⟩
  rcases le_total p m with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨by omega, h⟩

theorem chunk1 {m : ℕ}
    (hlo : 583 ≤ m) (hhi : m < 833)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact ⟨547, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨577, 599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨587, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨599, 601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨587, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨599, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨587, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨617, 619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨599, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨617, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨641, 643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨641, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨643, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨647, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨659, 661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨647, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨647, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨673, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨677, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨683, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨677, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨701, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨701, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨683, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨659, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨719, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨727, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨743, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨743, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨751, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨743, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨761, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨719, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨787, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨809, 811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨797, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨821, 823, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨821, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨827, 829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨821, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 853, by norm_num, by norm_num, by norm_num⟩

theorem chunk2 {m : ℕ}
    (hlo : 833 ≤ m) (hhi : m < 1083)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact ⟨827, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨827, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨827, 881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨857, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨857, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨821, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨827, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨881, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨881, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨857, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨887, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨887, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨911, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨919, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨929, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨937, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨929, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨941, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨953, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨967, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨947, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨977, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨971, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨983, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨971, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1009, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1019, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1013, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1021, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1031, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1019, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1013, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1031, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1033, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1049, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1013, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1039, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1061, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1031, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1049, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1103, by norm_num, by norm_num, by norm_num⟩

theorem chunk3 {m : ℕ}
    (hlo : 1083 ≤ m) (hhi : m < 1333)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact ⟨1069, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1051, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1013, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1091, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1091, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1093, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1069, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1091, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1103, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1049, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1049, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1091, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1097, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1109, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1097, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1151, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1091, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1103, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1097, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1151, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1163, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1171, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1163, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1129, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1187, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1117, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1187, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1187, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1181, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1171, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1151, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1213, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1217, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1153, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1229, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1187, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1217, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1201, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1217, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1223, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1213, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1237, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1231, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1249, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1277, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1277, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1279, 1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, 1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1289, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1283, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1289, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1301, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1301, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1297, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1259, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1237, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1319, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1283, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1289, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1361, by norm_num, by norm_num, by norm_num⟩

theorem chunk4 {m : ℕ}
    (hlo : 1333 ≤ m) (hhi : m < 1583)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact ⟨1237, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1289, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1301, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1303, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1327, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1367, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1283, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1367, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1373, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1327, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1381, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1319, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1409, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1427, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1427, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1381, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1429, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1433, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1429, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1409, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1451, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1427, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1439, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1439, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1451, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1451, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1481, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1481, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1487, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1487, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1489, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1453, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1489, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1459, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1493, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1427, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1493, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1487, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1499, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1499, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1511, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1487, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1531, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1499, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1549, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1553, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1553, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1543, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1511, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1559, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 1597, by norm_num, by norm_num, by norm_num⟩

theorem chunk5 {m : ℕ}
    (hlo : 1583 ≤ m) (hhi : m < 1833)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact absurd (by norm_num) hm
  · exact ⟨1571, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1489, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1583, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1579, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1597, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1549, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1607, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1607, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1609, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1607, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1597, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1553, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1583, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1609, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1667, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1619, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1621, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1619, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1627, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1667, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1697, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1667, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1663, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1699, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1669, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1721, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1637, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1699, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1721, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1697, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1709, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1721, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1733, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1667, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1637, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1741, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1733, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1747, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1721, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1787, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1733, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1733, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1709, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1801, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1759, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1801, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1721, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1787, 1877, by norm_num, by norm_num, by norm_num⟩

theorem chunk6 {m : ℕ}
    (hlo : 1833 ≤ m) (hhi : m < 2083)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact ⟨1789, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1787, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1753, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1823, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1847, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1847, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1871, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1871, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1877, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1871, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1871, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1789, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1879, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1801, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1873, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1867, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1879, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1831, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1931, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1889, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1907, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1949, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1931, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1879, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1933, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1931, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1951, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1973, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1979, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1949, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1973, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1979, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2027, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨1997, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1993, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2027, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2003, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1999, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, 2053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2039, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2011, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2039, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2063, 2069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2053, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2063, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2063, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, 2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, 2083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2081, 2083, by norm_num, by norm_num, by norm_num⟩

theorem chunk7 {m : ℕ}
    (hlo : 2083 ≤ m) (hhi : m < 2333)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact absurd (by norm_num) hm
  · exact ⟨2081, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2087, 2089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2081, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2087, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2053, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2089, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2063, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2069, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2029, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2111, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2083, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2087, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2111, 2113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2099, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2017, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2039, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2129, 2131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2111, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2069, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2141, 2143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2081, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2087, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2129, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2111, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2111, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2113, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2089, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2087, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2153, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2131, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2137, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2141, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2161, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2203, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2207, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2207, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2099, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2207, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2207, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2237, 2239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2237, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2237, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2153, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2141, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2237, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2221, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2267, 2269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2267, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2251, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2267, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2243, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2207, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2267, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, 2287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2239, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2267, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2287, 2293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2287, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2237, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2287, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2287, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2273, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2309, 2311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2273, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2287, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2297, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2371, by norm_num, by norm_num, by norm_num⟩

theorem chunk8 {m : ℕ}
    (hlo : 2333 ≤ m) (hhi : m < 2583)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  interval_cases m
  · exact absurd (by norm_num) hm
  · exact ⟨2311, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, 2339, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2339, 2341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2333, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2339, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2341, 2347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2339, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2341, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2339, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2347, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2269, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2351, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2339, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2341, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2339, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2339, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2351, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2333, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2351, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2351, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, 2377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2357, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2381, 2383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2357, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2381, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2389, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2287, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2393, 2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2389, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2281, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2393, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2383, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, 2417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2393, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2311, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2399, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2417, 2423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2411, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2417, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2417, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2347, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2417, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, 2441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2437, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2437, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2381, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2377, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2447, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2459, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2417, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2473, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2417, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2293, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2417, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2437, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2417, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2371, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2383, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2477, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2423, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2441, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2447, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2423, 2621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2521, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2473, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2477, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2531, 2539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2531, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2531, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2539, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2549, 2551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2447, 2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2549, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, 2557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2531, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2459, 2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2531, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2467, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2549, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2557, 2579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2549, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, 2687, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2557, 2591, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2557, 2593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2521, 2633, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2539, 2617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) hm
  · exact ⟨2551, 2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, 2659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2543, 2621, by norm_num, by norm_num, by norm_num⟩

theorem finite_range {m : ℕ}
    (hlo : 583 ≤ m) (hhi : m < 2583)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  by_cases h : m < 833
  · exact chunk1 hlo h hm
  by_cases h' : m < 1083
  · exact chunk2 (by omega) h' hm
  by_cases h'' : m < 1333
  · exact chunk3 (by omega) h'' hm
  by_cases h3' : m < 1583
  · exact chunk4 (by omega) h3' hm
  by_cases h4 : m < 1833
  · exact chunk5 (by omega) h4 hm
  by_cases h5 : m < 2083
  · exact chunk6 (by omega) h5 hm
  by_cases h6 : m < 2333
  · exact chunk7 (by omega) h6 hm
  · exact chunk8 (by omega) hhi hm

/-- The stated step, restricted to
`m < 2583`. Explicitly non-progress. -/
theorem h1_subcase (m : ℕ)
    (hlo : 583 ≤ m) (hhi : m < 2583)
    (hm : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m :=
  finite_range hlo hhi hm

#print axioms criterion
#print axioms necessary
#print axioms chunk1
#print axioms chunk8
#print axioms finite_range
#print axioms h1_subcase

end A124867
