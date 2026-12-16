import Mathlib.Tactic

/-!
# Multitype SIR final size under detailed balance: exact identities

Iteration 40, Left to Solve biology problem
`multitype-final-size-detailed-balance-k3`.

Honest scope: this file does **not** prove Bizzotto–Ball–Britton
Conjecture 3.1 for `k = 3`, `|A| = 3` (the interior-maximiser
characterisation), and is explicitly non-progress against it.  It
proves exact algebraic/analytic facts about final-size solutions
that any such maximiser must satisfy, in the symmetric-matrix
formulation `S i j = π i * m i j` (so detailed balance is symmetry
of `S`, and the row sums are `∑ j, S i j = π i * r i`):

1. The exponential final-size equation implies
   its logarithmic form `π j * (-log (1 - τ j)) = ∑ i, S i j * τ i`.
2. Every final-size solution satisfies the weighted identity
   `∑ j, π j * (-log (1 - τ j)) = ∑ i, π i * r i * τ i`.
3. If all row-sum rates equal `r`, a uniform attack fraction `τ`
   solving `1 - τ = exp (-(r * τ))` is a final-size solution for
   every symmetric `S` with those row sums (existence of the scalar
   solution and maximality/uniqueness are not addressed).
4. The conjectured stationarity condition `1 / (1 - τ) - r = c` is
   equivalent to `τ = 1 - 1 / (c + r)`; with `c, r > 0` and `τ > 0`
   it forces `τ < 1` and `c + r > 1`.
5. If stationarity holds for all three types, the overall attack
   fraction is `1 - ∑ i, π i / (c + r i)` (when `∑ i, π i = 1`), and
   any final-size solution with that stationarity forces the exact
   constraint on `c`:
   `∑ i, π i * log (c + r i) = ∑ i, π i * r i * (1 - 1 / (c + r i))`.

Not claimed: that a maximiser exists, lies in the interior, or
satisfies stationarity; the bound `τ*` of Theorem 3.5; maximality
or uniqueness of any final-size solution; anything for `k ≠ 3`
(the proofs are written for `Fin 3`, though 1, 2, 4, 5 are
dimension-free in spirit).
-/

namespace Multitype40

open Finset

/-- The exponential final-size equation for type `j`, with
`A = ∑ i, S i j * τ i`, implies its logarithmic form. -/
theorem final_log_of_exp {πj τj A : ℝ} (hπ : 0 < πj)
    (h : 1 - τj = Real.exp (-(A / πj))) :
    πj * (-Real.log (1 - τj)) = A := by
  have hlog : Real.log (1 - τj) = -(A / πj) := by
    rw [h, Real.log_exp]
  rw [hlog]
  field_simp

/-- Weighted identity satisfied by every final-size solution:
summing the logarithmic equations over types and using the row
sums of `S`.  Symmetry of `S` is not needed for this identity. -/
theorem weighted_log_identity {π r τ : Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℝ}
    (hrow : ∀ i, ∑ j, S i j = π i * r i)
    (hfinal : ∀ j, π j * (-Real.log (1 - τ j)) = ∑ i, S i j * τ i) :
    ∑ j, π j * (-Real.log (1 - τ j)) = ∑ i, π i * r i * τ i := by
  calc ∑ j, π j * (-Real.log (1 - τ j))
      = ∑ j, ∑ i, S i j * τ i :=
        Finset.sum_congr rfl fun j _ => hfinal j
    _ = ∑ i, ∑ j, S i j * τ i := Finset.sum_comm
    _ = ∑ i, π i * r i * τ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, hrow i]

/-- Uniform attack fraction: if every row-sum rate equals `r`, any
scalar `τ` with `1 - τ = exp (-(r * τ))` solves the final-size
equation for every type, for every symmetric `S` (detailed balance)
with row sums `π i * r`. -/
theorem uniform_is_final_size {π : Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℝ}
    {r τ : ℝ}
    (hπ : ∀ j, 0 < π j)
    (hsym : ∀ i j, S i j = S j i)
    (hrow : ∀ i, ∑ j, S i j = π i * r)
    (hτ : 1 - τ = Real.exp (-(r * τ))) (j : Fin 3) :
    1 - τ = Real.exp (-((∑ i, S i j * τ) / π j)) := by
  have hsum : (∑ i, S i j * τ) = π j * r * τ := by
    calc (∑ i, S i j * τ) = (∑ i, S j i) * τ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]
      _ = π j * r * τ := by rw [hrow j]
  rw [hτ, hsum, show π j * r * τ = π j * (r * τ) by ring,
    mul_div_cancel_left₀ _ (ne_of_gt (hπ j))]

/-- The conjectured stationarity condition, as algebra:
`1 / (1 - τ) - r = c` iff `τ = 1 - 1 / (c + r)`. -/
theorem stationarity_iff {c r τ : ℝ} (hτ : τ < 1) :
    1 / (1 - τ) - r = c ↔ τ = 1 - 1 / (c + r) := by
  have hne : (1 - τ) ≠ 0 := by linarith
  constructor
  · intro h
    have h1 : 1 / (1 - τ) = c + r := by linarith
    have h2 : 1 - τ = 1 / (c + r) := by
      rw [← h1, one_div (1 / (1 - τ)), one_div (1 - τ), inv_inv]
    linarith
  · intro h
    have h2 : 1 - τ = 1 / (c + r) := by linarith
    rw [h2, one_div (1 / (c + r)), one_div (c + r), inv_inv]
    linarith

/-- Stationarity with `c, r > 0` and a positive attack fraction
forces `τ < 1` and `c + r > 1`. -/
theorem tau_bounds_of_stationarity {c r τ : ℝ}
    (hc : 0 < c) (hr : 0 < r) (h : τ = 1 - 1 / (c + r)) (hτ : 0 < τ) :
    τ < 1 ∧ 1 < c + r := by
  have hpos : 0 < 1 / (c + r) := by positivity
  constructor
  · rw [h]; linarith
  · have hlt : 1 / (c + r) < 1 := by
      have hpos' := hτ
      rw [h] at hpos'
      linarith
    have hcr : 0 < c + r := by linarith
    rw [div_lt_one hcr] at hlt
    linarith

/-- Overall attack fraction under stationarity at all three types. -/
theorem average_eq_of_stationarity {π r τ : Fin 3 → ℝ} {c : ℝ}
    (hπsum : ∑ i, π i = 1)
    (hstat : ∀ i, τ i = 1 - 1 / (c + r i)) :
    ∑ i, π i * τ i = 1 - ∑ i, π i / (c + r i) := by
  calc ∑ i, π i * τ i = ∑ i, (π i - π i / (c + r i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hstat i]
        ring
    _ = 1 - ∑ i, π i / (c + r i) := by
        rw [Finset.sum_sub_distrib, hπsum]

/-- Exact constraint on the stationarity constant: a final-size
solution satisfying `τ i = 1 - 1 / (c + r i)` at all three types
forces `∑ i, π i * log (c + r i)
  = ∑ i, π i * r i * (1 - 1 / (c + r i))`. -/
theorem stationarity_c_identity {π r τ : Fin 3 → ℝ}
    {S : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hrow : ∀ i, ∑ j, S i j = π i * r i)
    (hfinal : ∀ j, π j * (-Real.log (1 - τ j)) = ∑ i, S i j * τ i)
    (hstat : ∀ i, τ i = 1 - 1 / (c + r i)) :
    ∑ i, π i * Real.log (c + r i)
      = ∑ i, π i * r i * (1 - 1 / (c + r i)) := by
  have hid := weighted_log_identity hrow hfinal
  have hlog : ∀ i, -Real.log (1 - τ i) = Real.log (c + r i) := by
    intro i
    have h2 : 1 - τ i = 1 / (c + r i) := by rw [hstat i]; ring
    rw [h2, one_div, Real.log_inv, neg_neg]
  calc ∑ i, π i * Real.log (c + r i)
      = ∑ i, π i * (-Real.log (1 - τ i)) := by
        exact Finset.sum_congr rfl fun i _ => by rw [hlog i]
    _ = ∑ i, π i * r i * τ i := hid
    _ = ∑ i, π i * r i * (1 - 1 / (c + r i)) := by
        exact Finset.sum_congr rfl fun i _ => by rw [hstat i]

end Multitype40

#print axioms Multitype40.final_log_of_exp
#print axioms Multitype40.weighted_log_identity
#print axioms Multitype40.uniform_is_final_size
#print axioms Multitype40.stationarity_iff
#print axioms Multitype40.tau_bounds_of_stationarity
#print axioms Multitype40.average_eq_of_stationarity
#print axioms Multitype40.stationarity_c_identity
