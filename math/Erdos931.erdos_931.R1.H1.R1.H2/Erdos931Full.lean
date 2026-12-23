import Mathlib.Tactic

/-!
# Erdos931.erdos_931.R1.H1.R1.H2 — full proof

Stated H2: for all `k₁ k₂ n₁ n₂ : ℕ`, if
`3 ≤ k₂`, `k₂ ≤ k₁`, `n₁ + k₁ ≤ n₂`, and
`n₂ = 7 ∧ k₂ = 3 ∧ (n₁ + k₁ = 5 ∨ n₁ + k₁ = 6)`,
then the prime factors of `∏ i ∈ Icc 1 k₁, (n₁ + i)`
equal those of `∏ j ∈ Icc 1 k₂, (n₂ + j)`, and the
latter set has card at most `3`.

This is a full proof of the exact stated H2,
chosen under an easy-problem steer: the
hypotheses leave only seven pairs `(n₁, k₁)`,
namely `(2,3), (1,4), (0,5), (3,3), (2,4),
(1,5), (0,6)`, against `(n₂, k₂) = (7, 3)`;
each case is checked by kernel computation
(`decide +kernel` disclosed).
Definitions are standard (`Nat.primeFactors`).
No placeholders (words in this comment only).
-/

namespace Erdos931Full

open Finset in
/-- Exact stated H2, proved in full. -/
theorem h2 :
    ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ →
      n₁ + k₁ ≤ n₂ →
      (n₂ = 7 ∧ k₂ = 3 ∧
        (n₁ + k₁ = 5 ∨ n₁ + k₁ = 6)) →
      ((∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors.card ≤ 3) := by
  intro k₁ k₂ n₁ n₂ _ hk _ h
  obtain ⟨rfl, rfl, hsum⟩ := h
  have hk1 : k₁ ≤ 6 := by omega
  have hn1 : n₁ ≤ 3 := by omega
  interval_cases k₁ <;> interval_cases n₁ <;>
    first | omega | decide +kernel

/-- The common prime-factor set is `{2, 3, 5}`. -/
theorem primeFactors_rhs :
    (∏ j ∈ Finset.Icc 1 3, (7 + j)).primeFactors =
      {2, 3, 5} := by decide +kernel

#print axioms h2
#print axioms primeFactors_rhs

end Erdos931Full
