import Mathlib.Tactic

/-!
# e-byz-line-search — subcases (explicitly non-progress)

Stated problem (title): linear search with 3 robots, 1 Byzantine:
optimal competitive ratio (catalogue known: lower ≈ 5.23, upper
7.437011, May 2026, improving 8.653055).  Own explicit definitions
below; not claimed as a proof of the posed target.  The optimal
ratio is untouched; only elementary shadows are formalised: two
agreeing claims from distinct robots certify the target when at most
one robot is Byzantine, one claim never certifies, unit-speed
reachability and return-trip lower bounds, the 2/1 side split of
three robots, doubling-excursion cost, and catalogue-constant
arithmetic.

Genuine attempt (side probe, byz128_search.py, not formalised): a
crude phase model (return-to-origin excursions of length a^k, 2/1
side split alternating, confirmation trip after an honest claim,
false-claim diversion costs) has worst ratio 9.874 at a = 2 with a
silent Byzantine, 13.819 with one false claim and 17.749 with a
false claim every round — all worse than the catalogue upper bound
7.437011, so the phase model is far from the known algorithms.
Single-robot doubling worst ratio 8.874 at a = 2.  No improved
strategy and no lower-bound argument found.
-/

namespace ByzLineSearchSubcases

/-- Robots are `Fin 3`; `byz` is the (at most one) Byzantine robot. -/
def Honest (byz i : Fin 3) : Prop := i ≠ byz

/-- Two distinct claimants: at least one is honest. -/
theorem exists_honest_of_two_claimants {byz i j : Fin 3} (hij : i ≠ j) :
    Honest byz i ∨ Honest byz j := by
  by_cases hi : i = byz
  · right; intro hj; exact hij (hi.trans hj.symm)
  · left; exact hi

/-- Two agreeing claims certify the target, if honest robots only
claim the true target position `target`. -/
theorem eq_target_of_two_claims {byz i j : Fin 3} {claim : Fin 3 → ℝ}
    {target : ℝ} (hij : i ≠ j) (hagree : claim i = claim j)
    (hhonest : ∀ r, Honest byz r → claim r = target) :
    claim i = target := by
  rcases exists_honest_of_two_claimants (byz := byz) hij with hi | hj
  · exact hhonest i hi
  · rw [hagree]; exact hhonest j hj

/-- One claim never certifies: the claimant could be the Byzantine
robot, claiming a point other than the target. -/
theorem one_claim_not_certify (i : Fin 3) (target : ℝ) :
    ∃ byz : Fin 3, ∃ claim : Fin 3 → ℝ,
      (∀ r, Honest byz r → claim r = target) ∧ claim i ≠ target := by
  refine ⟨i, fun r => if r = i then target + 1 else target, ?_, ?_⟩
  · intro r hr
    simp [Honest] at hr
    simp [hr]
  · simp

/-- Unit speed from the origin: position at time `t ≥ 0` is at most
`t` in absolute value. -/
theorem abs_pos_le_of_unit_speed {x : ℝ → ℝ} (hx0 : x 0 = 0)
    (hspeed : ∀ s t, |x t - x s| ≤ |t - s|) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ t := by
  have h := hspeed 0 t
  rw [hx0] at h
  simpa [abs_of_nonneg ht] using h

/-- Reaching a target at distance `d` takes time at least `d`:
the competitive ratio of any strategy is at least 1. -/
theorem le_time_of_reach {x : ℝ → ℝ} (hx0 : x 0 = 0)
    (hspeed : ∀ s t, |x t - x s| ≤ |t - s|) {t d : ℝ} (ht : 0 ≤ t)
    (hrech : |x t| = d) : d ≤ t := by
  rw [← hrech]; exact abs_pos_le_of_unit_speed hx0 hspeed ht

/-- Return trip: a robot at distance `L` at time `s` and back at the
origin at time `t ≥ s` needs `t - s ≥ L`. -/
theorem return_time_ge {x : ℝ → ℝ}
    (hspeed : ∀ s t, |x t - x s| ≤ |t - s|) {s t L : ℝ} (hst : s ≤ t)
    (hs : |x s| = L) (ht : x t = 0) : L ≤ t - s := by
  have h := hspeed s t
  rw [ht] at h
  simp only [zero_sub, abs_neg] at h
  rw [hs] at h
  rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at h

/-- Excursion cost: out to distance `L` and back to the origin
takes at least `2L` in total. -/
theorem excursion_time_ge {x : ℝ → ℝ} (hx0 : x 0 = 0)
    (hspeed : ∀ s t, |x t - x s| ≤ |t - s|) {s t L : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hL : |x s| = L) (ht : x t = 0) :
    2 * L ≤ t := by
  have h1 : L ≤ s := le_time_of_reach hx0 hspeed hs hL
  have h2 : L ≤ t - s := return_time_ge hspeed hst hL ht
  linarith

/-- Three robots split between two sides: some side gets at least
two robots. -/
theorem exists_same_side (side : Fin 3 → Bool) :
    ∃ i j : Fin 3, i ≠ j ∧ side i = side j := by
  by_contra h
  push Not at h
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  cases h0 : side 0 <;> cases h1 : side 1 <;> cases h2 : side 2 <;>
    simp [h0, h1, h2] at h01 h02 h12

/-- Three robots split between two sides: some side gets at most
one robot (the minority side is thinly covered). -/
theorem exists_minority_side (side : Fin 3 → Bool) :
    ∃ b : Bool, (Finset.univ.filter (fun i => side i = b)).card ≤ 1 ∨
      (Finset.univ.filter (fun i => side i = !b)).card ≤ 1 := by
  revert side; decide

/-- Doubling excursions: total return-trip length of excursions
`1, 2, 4, …, 2^(n-1)` is `2^(n+1) - 2`. -/
theorem doubling_cost (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 * 2 ^ k = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 2 ^ (n + 1) ≥ 2 := by
      calc 2 ^ (n + 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
    have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    omega

/-- Confirmation cost: a confirmer starting at the origin at claim
time needs at least `d` further time to reach a claimed point at
distance `d`. -/
theorem confirmation_time_ge {x : ℝ → ℝ} {s t d : ℝ}
    (hspeed : ∀ a b, |x b - x a| ≤ |b - a|) (hst : s ≤ t)
    (hs : x s = 0) (ht : |x t| = d) : d ≤ t - s := by
  have h := hspeed s t
  rw [hs] at h
  simp only [sub_zero] at h
  rw [ht, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)] at h
  exact h

/-- Catalogue-constant arithmetic: the known window is nonempty
and lies above the trivial ratio bound 1. -/
theorem constants_window :
    (1 : ℝ) < 5.23 ∧ (5.23 : ℝ) < 7.437011 ∧
      (7.437011 : ℝ) < 8.653055 := by
  norm_num

theorem constants_gap : (7.437011 : ℝ) - 5.23 < 2.21 := by norm_num

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ byz i j : Fin 3, i ≠ j → Honest byz i ∨ Honest byz j) ∧
    (∀ side : Fin 3 → Bool, ∃ i j : Fin 3, i ≠ j ∧ side i = side j) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range n, 2 * 2 ^ k = 2 ^ (n + 1) - 2) ∧
    (1 : ℝ) < 5.23 ∧ (5.23 : ℝ) < 7.437011 := by
  refine ⟨fun byz i j hij => exists_honest_of_two_claimants hij,
    exists_same_side, doubling_cost, ?_, ?_⟩
  · norm_num
  · norm_num

#print axioms exists_honest_of_two_claimants
#print axioms eq_target_of_two_claims
#print axioms one_claim_not_certify
#print axioms abs_pos_le_of_unit_speed
#print axioms excursion_time_ge
#print axioms exists_same_side
#print axioms exists_minority_side
#print axioms doubling_cost
#print axioms confirmation_time_ge
#print axioms constants_window
#print axioms main_subcase

end ByzLineSearchSubcases
