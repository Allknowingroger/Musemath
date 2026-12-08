import OMAReductions.R_oeis_a152484_R1
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Step oeis-a152484.R1.H1: hypothesis H1 of reduction oeis-a152484.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found that this
-- target's upstream pull request (PR #222617) is closed and merged
-- and this proof file is already present on upstream main.
-- Disclosure: the absence check on this path returned the upstream
-- proof body, so it was seen; this proof is written by a different
-- route (classifying even and odd semiprimes) and no code was copied.
--
-- H1 := ∀ n ∈ ({1, 3, 5, 7, 9, 11, 17, 33} : Set ℕ), Odd n ∧
--   ¬ ∃ a b : ℕ, Even a ∧ IsSemiprime a ∧ Odd b ∧ IsSemiprime b ∧
--     n = a + b
--
-- Proof: an even semiprime is `2q` with `q` prime; an odd semiprime
-- is a product of two odd primes, hence at least `9` and never one
-- of `11, 13, 19, 23, 27, 29`. For a listed `n ≤ 33` this forces
-- `q ≤ 12`, and the prime values of `q` leave only impossible
-- values for the odd summand.

namespace OeisA152484H1

/-- A semiprime is a product of two primes. -/
private lemma exists_prime_mul_of_isSemiprime {n : ℕ} (h : OMA.S_oeis_a152484.IsSemiprime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
  have hp : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hn : n ≠ 0 := by
    rintro rfl
    simp [OMA.S_oeis_a152484.IsSemiprime] at h
  have hprod := Nat.prod_primeFactorsList hn
  rw [hpq] at hprod
  simp at hprod
  exact ⟨p, q, hp, hq, hprod.symm⟩

/-- An even semiprime is twice a prime. -/
private lemma even_semiprime {a : ℕ} (hae : Even a) (ha : OMA.S_oeis_a152484.IsSemiprime a) :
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
    (hb : OMA.S_oeis_a152484.IsSemiprime b) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 3 ≤ r ∧ 3 ≤ s ∧ b = r * s := by
  obtain ⟨r, s, hr, hs, rfl⟩ := exists_prime_mul_of_isSemiprime hb
  obtain ⟨hro, hso⟩ := Nat.odd_mul.mp hbo
  exact ⟨r, s, hr, hs, (Nat.Prime.odd_iff hr).mp hro,
    (Nat.Prime.odd_iff hs).mp hso, rfl⟩

/-- An odd semiprime is at least `9`. -/
private lemma odd_semiprime_ge_nine {b : ℕ} (hbo : Odd b)
    (hb : OMA.S_oeis_a152484.IsSemiprime b) : 9 ≤ b := by
  obtain ⟨r, s, -, -, hr3, hs3, rfl⟩ := odd_semiprime_factors hbo hb
  calc 9 = 3 * 3 := rfl
    _ ≤ r * s := Nat.mul_le_mul hr3 hs3

/-- No odd semiprime equals one of `11, 13, 19, 23, 27, 29`:
both prime factors would be at most `9`, and the finitely many
possibilities do not multiply to any of these values. -/
private lemma odd_semiprime_not_mem {b : ℕ} (hbo : Odd b)
    (hb : OMA.S_oeis_a152484.IsSemiprime b)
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
theorem h1 :
    ∀ n ∈ ({1, 3, 5, 7, 9, 11, 17, 33} : Set ℕ), Odd n ∧
      ¬ ∃ a b : ℕ, Even a ∧ OMA.S_oeis_a152484.IsSemiprime a ∧ Odd b ∧
        OMA.S_oeis_a152484.IsSemiprime b ∧ n = a + b := by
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

end OeisA152484H1

theorem OMA.solution : OMA.R_oeis_a152484_R1.H1 :=
  OeisA152484H1.h1
