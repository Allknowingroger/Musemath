import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Left to Solve step oeis-a152484.R1.H1

OEIS A152484 lists the odd numbers that are not the sum of an even
semiprime and an odd semiprime: `1, 3, 5, 7, 9, 11, 17, 33`
(conjectured complete). This file proves hypothesis `H1` of
reduction `oeis-a152484.R1`: each of those eight numbers is indeed
odd and not such a sum. The complementary statement, that every
other odd number is such a sum, is open and is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a152484.R1.H1
Source sequence: https://oeis.org/A152484
Exact formal statement verified 2026-12-08 from
`reductions/oeis-a152484.R1.lean` and
`statements/oeis-a152484.lean` in
`lefttosolve2/open-math-agents` (reduction blob
`9fc76c955e2f469cb6389fe00a5589e840a7ea3c`, statement blob
`5b12093c652c1cba1bdca262e5239a68fe4654f4`).

Proof idea: an even semiprime is `2q` with `q` prime, and an odd
semiprime is a product of two odd primes, hence at least `9` and
never one of `11, 13, 19, 23, 27, 29`. For a listed `n ≤ 33` this
forces `q ≤ 12`, and checking the prime values of `q` leaves only
values of the odd summand that are either below `9` or in that
excluded list.

Status note (2026-12-08): duplicate-disclosed. Checking before
proof work found that this target's upstream pull request
(`lefttosolve2/open-math-agents` PR #222617, title
`oeis-a152484.R1.H1`) is now closed and merged, and
`proofs/oeis-a152484.R1.H1.lean` is present on upstream main
(blob `004738f7af701bf82ebc352f3b428cc0e721c51b`). Disclosure: the
absence check on that path returned the upstream proof body, so it
was seen; the proof below is written by a different route
(classifying even and odd semiprimes, rather than splitting on the
even summand) and no code was copied. This is a verified local
proof for the Musemath repository, not a claim to a new upstream
solution. No fork or upstream pull request has been opened from it.
-/

namespace Musemath.OeisA152484

/-- `n` is a semiprime: a product of exactly two primes counted
with multiplicity. This replicates the upstream definition in
`OMA.S_oeis_a152484`. -/
def IsSemiprime (n : ℕ) : Prop :=
  n.primeFactorsList.length = 2

/-- A semiprime is a product of two primes. -/
private lemma exists_prime_mul_of_isSemiprime {n : ℕ} (h : IsSemiprime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
  have hp : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hn : n ≠ 0 := by
    rintro rfl
    simp [IsSemiprime] at h
  have hprod := Nat.prod_primeFactorsList hn
  rw [hpq] at hprod
  simp at hprod
  exact ⟨p, q, hp, hq, hprod.symm⟩

/-- An even semiprime is twice a prime. -/
private lemma even_semiprime {a : ℕ} (hae : Even a) (ha : IsSemiprime a) :
    ∃ q : ℕ, q.Prime ∧ a = 2 * q := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_prime_mul_of_isSemiprime ha
  rcases hp.eq_two_or_odd' with rfl | hpodd
  · exact ⟨q, hq, rfl⟩
  · rcases hq.eq_two_or_odd' with rfl | hqodd
    · exact ⟨p, hp, by ring⟩
    · exact absurd hae (Nat.not_even_iff_odd.mpr (hpodd.mul hqodd))

/-- The two prime factors of an odd semiprime are odd primes,
hence at least `3` each. -/
private lemma odd_semiprime_factors {b : ℕ} (hbo : Odd b)
    (hb : IsSemiprime b) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 3 ≤ r ∧ 3 ≤ s ∧ b = r * s := by
  obtain ⟨r, s, hr, hs, rfl⟩ := exists_prime_mul_of_isSemiprime hb
  obtain ⟨hro, hso⟩ := Nat.odd_mul.mp hbo
  exact ⟨r, s, hr, hs, (Nat.Prime.odd_iff hr).mp hro,
    (Nat.Prime.odd_iff hs).mp hso, rfl⟩

/-- An odd semiprime is at least `9`. -/
private lemma odd_semiprime_ge_nine {b : ℕ} (hbo : Odd b)
    (hb : IsSemiprime b) : 9 ≤ b := by
  obtain ⟨r, s, -, -, hr3, hs3, rfl⟩ := odd_semiprime_factors hbo hb
  calc 9 = 3 * 3 := rfl
    _ ≤ r * s := Nat.mul_le_mul hr3 hs3

/-- No odd semiprime equals one of `11, 13, 19, 23, 27, 29`:
both prime factors would be at most `9`, and the finitely many
possibilities do not multiply to any of these values. -/
private lemma odd_semiprime_not_mem {b : ℕ} (hbo : Odd b)
    (hb : IsSemiprime b)
    (hmem : b ∈ ({11, 13, 19, 23, 27, 29} : Set ℕ)) : False := by
  obtain ⟨r, s, hr, hs, hr3, hs3, rfl⟩ := odd_semiprime_factors hbo hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hrle : r ≤ 9 := by
    by_contra h
    have h : 10 ≤ r := by omega
    have hge : 10 * 3 ≤ r * s := Nat.mul_le_mul h hs3
    omega
  have hsle : s ≤ 9 := by
    by_contra h
    have h : 10 ≤ s := by omega
    have hge : 3 * 10 ≤ r * s := Nat.mul_le_mul hr3 h
    omega
  interval_cases r <;> interval_cases s <;>
    first
      | omega
      | exact absurd hr (by decide)
      | exact absurd hs (by decide)

/-- Hypothesis `H1` of reduction `oeis-a152484.R1`: each of
`1, 3, 5, 7, 9, 11, 17, 33` is odd and is not an even semiprime
plus an odd semiprime. -/
theorem main :
    ∀ n ∈ ({1, 3, 5, 7, 9, 11, 17, 33} : Set ℕ), Odd n ∧
      ¬ ∃ a b : ℕ, Even a ∧ IsSemiprime a ∧ Odd b ∧ IsSemiprime b ∧
        n = a + b := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, ?_⟩ <;>
    rintro ⟨a, b, hae, ha, hbo, hb, hab⟩
  all_goals
    obtain ⟨q, hq, haq⟩ := even_semiprime hae ha
    rw [haq] at hab
    have hb9 : 9 ≤ b := odd_semiprime_ge_nine hbo hb
    have hqle : q ≤ 12 := by omega
    have hq2 : 2 ≤ q := hq.two_le
    interval_cases q <;>
      first
        | exact absurd hq (by decide)
        | omega
        | exact odd_semiprime_not_mem hbo hb (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            omega)

end Musemath.OeisA152484

#print axioms Musemath.OeisA152484.main
