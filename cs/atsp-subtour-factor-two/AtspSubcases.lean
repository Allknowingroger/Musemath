import Mathlib.Tactic

/-!
# ATSP subtour LP factor two — subcases

Own explicit definitions.  Explicitly non-progress: whether the
asymmetric TSP subtour LP is always within a factor 2 of the
optimal tour is untouched.  We prove that a tour's indicator is
feasible for the subtour LP with equal cost (so the LP optimum is
at most the tour cost), a uniform lower bound on feasible costs,
cost scaling, and that for three vertices every feasible point is
a convex combination of the two directed 3-cycles, so the LP
optimum equals the optimal tour cost there (integrality ratio 1).
-/

namespace Atsp

open Finset

/-- Feasibility for the subtour LP on `Fin n`: nonnegative, zero
diagonal, out-flow and in-flow 1 at every vertex, and at least 1
leaving every nonempty proper vertex set. -/
def Feasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, x i i = 0) ∧
  (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) ∧
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    1 ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, x i j

/-- Cost of a flow `x` under costs `c`. -/
def cost {n : ℕ} (c x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i j * c i j

/-- The indicator flow of a successor function `f`. -/
def indicator {n : ℕ} (f : Fin n → Fin n) : Fin n → Fin n → ℝ :=
  fun i j => if f i = j then 1 else 0

/-- A tour successor function: bijective, no fixed points, and
every nonempty proper set has a vertex whose successor leaves it
(no proper invariant set, i.e. a single cycle). -/
def IsTour {n : ℕ} (f : Fin n → Fin n) : Prop :=
  Function.Bijective f ∧ (∀ i, f i ≠ i) ∧
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, f i ∉ S

theorem tour_indicator_feasible {n : ℕ} {f : Fin n → Fin n}
    (hf : IsTour f) : Feasible (indicator f) := by
  obtain ⟨hbij, hfix, hesc⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold indicator; split_ifs <;> norm_num
  · intro i
    simp [indicator, hfix i]
  · intro i
    simp [indicator]
  · intro j
    obtain ⟨i, hi⟩ := hbij.2 j
    have : (∑ i', indicator f i' j) = indicator f i j := by
      apply Finset.sum_eq_single i
      · intro i' _ hi'
        simp only [indicator]
        split_ifs with h
        · exact absurd (hbij.1 (h.trans hi.symm)) hi'
        · rfl
      · simp
    rw [this]
    simp [indicator, hi]
  · intro S hS hSne
    obtain ⟨i, hiS, hiout⟩ := hesc S hS hSne
    have hterm : (1 : ℝ) ≤ ∑ j ∈ Finset.univ \ S, indicator f i j := by
      have hmem : f i ∈ Finset.univ \ S := by
        simp [hiout]
      calc (1 : ℝ) = indicator f i (f i) := by simp [indicator]
        _ ≤ ∑ j ∈ Finset.univ \ S, indicator f i j :=
            Finset.single_le_sum (fun j _ => by unfold indicator; split_ifs <;> norm_num) hmem
    calc (1 : ℝ) ≤ ∑ j ∈ Finset.univ \ S, indicator f i j := hterm
      _ ≤ ∑ i' ∈ S, ∑ j ∈ Finset.univ \ S, indicator f i' j :=
          Finset.single_le_sum
            (fun i' _ => Finset.sum_nonneg fun j _ => by unfold indicator; split_ifs <;> norm_num)
            hiS

theorem cost_indicator {n : ℕ} (c : Fin n → Fin n → ℝ)
    (f : Fin n → Fin n) :
    cost c (indicator f) = ∑ i, c i (f i) := by
  unfold cost indicator
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Uniform lower bound: if every off-diagonal cost is at least
`m`, every feasible flow costs at least `n * m`. -/
theorem feasible_cost_ge {n : ℕ} {c x : Fin n → Fin n → ℝ} {m : ℝ}
    (hx : Feasible x) (hm : ∀ i j, i ≠ j → m ≤ c i j) :
    n * m ≤ cost c x := by
  obtain ⟨hnn, hdiag, hout, -, -⟩ := hx
  have hrow : ∀ i, m ≤ ∑ j, x i j * c i j := by
    intro i
    calc m = m * ∑ j, x i j := by rw [hout i]; ring
      _ = ∑ j, m * x i j := by rw [Finset.mul_sum]
      _ ≤ ∑ j, x i j * c i j := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : i = j
          · subst hij; simp [hdiag i]
          · have := hm i j hij
            have hnn' := hnn i j
            nlinarith [mul_le_mul_of_nonneg_right this hnn']
  calc (n : ℝ) * m = ∑ _i : Fin n, m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
    _ ≤ ∑ i, ∑ j, x i j * c i j := Finset.sum_le_sum fun i _ => hrow i
    _ = cost c x := rfl

theorem cost_smul {n : ℕ} (t : ℝ) (c x : Fin n → Fin n → ℝ) :
    cost (fun i j => t * c i j) x = t * cost c x := by
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Three vertices: every feasible point is the convex combination
`p • cycle₁ + (1-p) • cycle₂` of the two directed 3-cycles, where
`p = x 0 1`; hence its cost is the same combination of the cycle
costs and at least the cheaper cycle cost.  The integrality ratio
for `n = 3` is 1. -/
theorem three_cost_eq {c x : Fin 3 → Fin 3 → ℝ} (hx : Feasible x) :
    cost c x = x 0 1 * (c 0 1 + c 1 2 + c 2 0)
      + (1 - x 0 1) * (c 0 2 + c 2 1 + c 1 0) := by
  obtain ⟨hnn, hdiag, hout, hin, -⟩ := hx
  have h0 := hout 0
  have h1 := hout 1
  have h2 := hout 2
  have g1 := hin 1
  have g0 := hin 0
  simp [Fin.sum_univ_three, hdiag] at h0 h1 h2 g1 g0
  have e02 : x 0 2 = 1 - x 0 1 := by linarith
  have e21 : x 2 1 = 1 - x 0 1 := by linarith
  have e20 : x 2 0 = x 0 1 := by linarith
  have e10 : x 1 0 = 1 - x 0 1 := by linarith
  have e12 : x 1 2 = x 0 1 := by linarith
  -- x 0 2 = 1 - x 0 1, x 1 2 = x 0 1, x 2 0 = x 0 1,
  -- x 1 0 = 1 - x 0 1, x 2 1 = 1 - x 0 1
  unfold cost
  simp [Fin.sum_univ_three, hdiag, e02, e21, e20, e10, e12]
  ring

theorem three_min_le_cost {c x : Fin 3 → Fin 3 → ℝ} (hx : Feasible x) :
    min (c 0 1 + c 1 2 + c 2 0) (c 0 2 + c 2 1 + c 1 0) ≤ cost c x := by
  rw [three_cost_eq hx]
  have hp0 : 0 ≤ x 0 1 := hx.1 0 1
  have h0 := hx.2.2.1 0
  simp [Fin.sum_univ_three, hx.2.1] at h0
  have hp1 : x 0 1 ≤ 1 := by
    have := hx.1 0 2
    linarith
  rcases le_total (c 0 1 + c 1 2 + c 2 0) (c 0 2 + c 2 1 + c 1 0) with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr h)]

theorem main_subcase :
    (∀ {n : ℕ} {f : Fin n → Fin n}, IsTour f →
      Feasible (indicator f)) ∧
    (∀ {c x : Fin 3 → Fin 3 → ℝ}, Feasible x →
      min (c 0 1 + c 1 2 + c 2 0) (c 0 2 + c 2 1 + c 1 0)
        ≤ cost c x) :=
  ⟨fun hf => tour_indicator_feasible hf,
   fun hx => three_min_le_cost hx⟩

#print axioms tour_indicator_feasible
#print axioms cost_indicator
#print axioms feasible_cost_ge
#print axioms cost_smul
#print axioms three_cost_eq
#print axioms three_min_le_cost
#print axioms main_subcase

end Atsp
