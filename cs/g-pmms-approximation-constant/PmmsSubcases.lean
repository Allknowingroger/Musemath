import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Non-progress subcases for `g-pmms-approximation-constant`
(best approximation factor for pairwise maximin share (PMMS)
allocations; catalogue known `4 / 5 ≤ α ≤ (√79 - 5) / 4`).

Own explicit definitions only: an additive valuation `v` on items,
bundle value as a finset sum, and the two-agent maximin value of a
bundle `S` as the maximum over subsets `T ⊆ S` of
`min (value T) (value (S \ T))`.  Proved here are only elementary
shadows: bundle-value monotonicity and additivity, the two-agent
maximin value is attained, is nonnegative for nonnegative
valuations, and is at most half the bundle total; an attaining
split gives both sides at least the maximin value (the exact
two-agent case); holding at least half of a pair's total implies
the exact pairwise bound for that pair; approximation monotonicity
in the factor; and arithmetic for the catalogue window.  No
allocation algorithm and no approximation factor is proved; the
posed target is untouched.
-/

namespace PmmsSubcases

variable {ι : Type*} [DecidableEq ι] {v : ι → ℝ}

/-- Additive bundle value. -/
def value (v : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, v i

/-- Two-agent maximin value of a bundle, own explicit definition. -/
noncomputable def twoMMS (v : ι → ℝ) (S : Finset ι) : ℝ :=
  (S.powerset.image fun T => min (value v T) (value v (S \ T))).max'
    (by exact ⟨_, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset S), rfl⟩⟩)

omit [DecidableEq ι] in
theorem value_empty : value v (∅ : Finset ι) = 0 := by simp [value]

omit [DecidableEq ι] in
theorem value_singleton (a : ι) : value v {a} = v a := by simp [value]

omit [DecidableEq ι] in
theorem value_nonneg (hv : ∀ i, 0 ≤ v i) (S : Finset ι) :
    0 ≤ value v S :=
  Finset.sum_nonneg fun i _ => hv i

omit [DecidableEq ι] in
theorem value_mono (hv : ∀ i, 0 ≤ v i) {S T : Finset ι} (h : S ⊆ T) :
    value v S ≤ value v T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hv i

theorem value_union_disjoint {S T : Finset ι} (h : Disjoint S T) :
    value v (S ∪ T) = value v S + value v T :=
  Finset.sum_union h

theorem value_add_sdiff {S T : Finset ι} (h : T ⊆ S) :
    value v T + value v (S \ T) = value v S := by
  rw [← value_union_disjoint (Finset.disjoint_sdiff), Finset.union_comm, Finset.sdiff_union_of_subset h]

/-- The two-agent maximin value is attained by some split. -/
theorem exists_attains (S : Finset ι) :
    ∃ T ⊆ S, twoMMS v S = min (value v T) (value v (S \ T)) := by
  unfold twoMMS
  have h := Finset.max'_mem (S.powerset.image
    fun T => min (value v T) (value v (S \ T)))
    (by exact ⟨_, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset S), rfl⟩⟩)
  simp only [Finset.mem_image, Finset.mem_powerset] at h
  obtain ⟨T, hT, hTeq⟩ := h
  exact ⟨T, hT, hTeq.symm⟩

/-- The maximin value is at least each split's minimum. -/
theorem le_twoMMS {S T : Finset ι} (h : T ⊆ S) :
    min (value v T) (value v (S \ T)) ≤ twoMMS v S := by
  unfold twoMMS
  apply Finset.le_max'
  simp only [Finset.mem_image, Finset.mem_powerset]
  exact ⟨T, h, rfl⟩

theorem twoMMS_nonneg (hv : ∀ i, 0 ≤ v i) (S : Finset ι) :
    0 ≤ twoMMS v S := by
  have h := le_twoMMS (v := v) (S := S) (T := ∅) (Finset.empty_subset S)
  simp only [value_empty, Finset.sdiff_empty] at h
  rw [min_eq_left (value_nonneg hv S)] at h
  exact h

/-- The two-agent maximin value is at most half the bundle total. -/
theorem two_mul_twoMMS_le (S : Finset ι) :
    2 * twoMMS v S ≤ value v S := by
  obtain ⟨T, hT, hTeq⟩ := exists_attains (v := v) S
  have hsum := value_add_sdiff (v := v) hT
  rw [hTeq]
  rcases le_total (value v T) (value v (S \ T)) with h | h <;> simp [min_eq_left h, min_eq_right h] <;> linarith

theorem twoMMS_le_value (hv : ∀ i, 0 ≤ v i) (S : Finset ι) :
    twoMMS v S ≤ value v S := by
  have h1 := two_mul_twoMMS_le (v := v) S
  have h2 := value_nonneg hv S
  linarith

/-- Exact two-agent case: some split gives both sides at least the
maximin value. -/
theorem exists_split_ge (S : Finset ι) :
    ∃ T ⊆ S, twoMMS v S ≤ value v T ∧ twoMMS v S ≤ value v (S \ T) := by
  obtain ⟨T, hT, hTeq⟩ := exists_attains (v := v) S
  exact ⟨T, hT, by rw [hTeq]; exact min_le_left _ _,
    by rw [hTeq]; exact min_le_right _ _⟩

/-- A singleton bundle has two-agent maximin value zero for a
nonnegative valuation: one side of every split is empty. -/
theorem twoMMS_singleton (hv : ∀ i, 0 ≤ v i) (a : ι) :
    twoMMS v {a} = 0 := by
  apply le_antisymm _ (twoMMS_nonneg hv {a})
  obtain ⟨T, hT, hTeq⟩ := exists_attains (v := v) {a}
  rw [hTeq]
  rcases Finset.subset_singleton_iff.mp hT with rfl | rfl <;> simp [value_empty, value_singleton, hv a]

/-- Holding at least half of a pair's total value implies the exact
pairwise bound against that pair's two-agent maximin value. -/
theorem exact_of_half_le {A B : Finset ι} (hdisj : Disjoint A B)
    (h : value v B ≤ value v A) :
    twoMMS v (A ∪ B) ≤ value v A := by
  have h1 := two_mul_twoMMS_le (v := v) (A ∪ B)
  rw [value_union_disjoint hdisj] at h1
  linarith

/-- Approximation monotonicity: meeting a larger factor implies
meeting every smaller factor, for a nonnegative denominator. -/
theorem approx_mono {α β own denom : ℝ} (hβ : β ≤ α)
    (hdenom : 0 ≤ denom) (h : α * denom ≤ own) :
    β * denom ≤ own :=
  le_trans (by nlinarith [mul_le_mul_of_nonneg_right hβ hdenom]) h

theorem approx_zero {own denom : ℝ} (hown : 0 ≤ own) :
    (0 : ℝ) * denom ≤ own := by simp [hown]

/-- Catalogue window arithmetic: `4 / 5 < (√79 - 5) / 4 < 1`. -/
theorem constants_window :
    (4 : ℝ) / 5 < (Real.sqrt 79 - 5) / 4 ∧ (Real.sqrt 79 - 5) / 4 < 1 := by
  have h1 : (8.2 : ℝ) < Real.sqrt 79 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 79 < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem constants_gap : (0 : ℝ) < (Real.sqrt 79 - 5) / 4 - 4 / 5 := by
  have h := constants_window.1; linarith

theorem main_subcase (hv : ∀ i, 0 ≤ v i) (S : Finset ι) :
    (0 ≤ twoMMS v S ∧ 2 * twoMMS v S ≤ value v S) ∧
    (∃ T ⊆ S, twoMMS v S ≤ value v T ∧ twoMMS v S ≤ value v (S \ T)) ∧
    (4 : ℝ) / 5 < (Real.sqrt 79 - 5) / 4 :=
  ⟨⟨twoMMS_nonneg hv S, two_mul_twoMMS_le S⟩, exists_split_ge S,
    constants_window.1⟩

#print axioms value_nonneg
#print axioms value_mono
#print axioms value_add_sdiff
#print axioms exists_attains
#print axioms le_twoMMS
#print axioms twoMMS_nonneg
#print axioms two_mul_twoMMS_le
#print axioms exists_split_ge
#print axioms twoMMS_singleton
#print axioms exact_of_half_le
#print axioms approx_mono
#print axioms constants_window
#print axioms main_subcase

end PmmsSubcases
