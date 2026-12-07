import OMAStatements.S_mo_145263
import Mathlib.Data.Nat.Factors

/-!
# Left to Solve problem mo-145263

Sums of two consecutive odd primes have at least three prime factors
counted with multiplicity: https://mathoverflow.net/questions/145263
Problem page: https://lefttosolve.com/p/mo-145263

Proof idea: the midpoint `(p + q) / 2` lies strictly between `p` and
`q`, so by consecutiveness it is not prime; hence it contributes at
least two prime factors, and the factor `2` in `p + q = 2 * midpoint`
contributes a third.

Status note (2026-12-07): checking before proof work found that this
target already has an open upstream pull request
(`lefttosolve2/open-math-agents` PR #157339), although the proof was
absent from upstream main at check time. This file is our own proof,
written without reading that pull request's proof, and is a verified
local proof for the Musemath repository, not a claim to a new upstream
solution. No fork or upstream pull request has been opened from it.
-/


/-- Sums of two consecutive odd primes have at least three prime
factors counted with multiplicity. -/
private theorem mo145263_main : ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    3 ≤ (p + q).primeFactorsList.length := by
  intro p q hp hq hp3 hpq hbetween
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hpodd.add_odd hqodd
  -- hm : p + q = m + m, and p < m < q
  have hpm : p < m := by omega
  have hmq : m < q := by omega
  have hmnotprime : ¬ m.Prime := hbetween m hpm hmq
  have hmge : 4 ≤ m := by omega
  -- m has a prime divisor r, and the cofactor is at least 2
  obtain ⟨r, hrprime, hrdvd⟩ :=
    Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨k, hk⟩ := hrdvd
  have hkge : 2 ≤ k := by
    by_contra h
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hmnotprime (hk ▸ hrprime)
  have hlen_k : 1 ≤ k.primeFactorsList.length := by
    have hne : k.primeFactorsList ≠ [] :=
      (Nat.primeFactorsList_ne_nil k).mpr (by omega)
    by_contra hlen
    have hzero : k.primeFactorsList.length = 0 := by omega
    exact hne (List.length_eq_zero_iff.mp hzero)
  have hlen_m : 2 ≤ m.primeFactorsList.length := by
    have hperm := Nat.perm_primeFactorsList_mul
      (show r ≠ 0 by exact hrprime.ne_zero) (show k ≠ 0 by omega)
    rw [← hk] at hperm
    have hlen := hperm.length_eq
    rw [Nat.primeFactorsList_prime hrprime] at hlen
    simp at hlen
    omega
  have hsum : p + q = 2 * m := by omega
  have hperm := Nat.perm_primeFactorsList_mul
    (show (2 : ℕ) ≠ 0 by decide) (show m ≠ 0 by omega)
  rw [← hsum] at hperm
  have hlen := hperm.length_eq
  rw [Nat.primeFactorsList_prime Nat.prime_two] at hlen
  simp at hlen
  omega

theorem OMA.solution : type_of% @OMA.S_mo_145263.main :=
  mo145263_main
