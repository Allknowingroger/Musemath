import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# best-fit-random-order — non-progress subcases (entry 552)

Own explicit definitions.  The random-order Best Fit ratio —
catalogue window between `1.15582656` and `3 / 2 - 10 ^ (-10)`,
title asking below `1.49` or above `1.16` — is untouched; no
upper bound, lower bound or expected-ratio analysis is given
here.

Proved shadows: total size is at most the number of bins in any
packing (volume bound); items larger than `1 / 2` need distinct
bins, so their count is at most the number of bins; two items
above `1 / 2` never share a bin and three items at most `1 / 3`
always fit together; a complementary pair fills a bin exactly;
bin loads sum to the total size, so some bin is at least and
some bin at most the average load; if all but one bin are more
than half full the bin count is below twice the total size plus
one, and if all but `k` bins are more than two-thirds full the
bin count is at most `3 / 2` times the total size plus `k` (the
arithmetic shadow of the `3 / 2` scale); a Best Fit choice
leaves no more remaining space than any other feasible bin, and
placing an item that fits somewhere opens no new bin;
permuting the arrival order preserves total size and the count
of large items, so the volume and large-item bounds are
order-independent.
-/

namespace BestFitSubcases

open Finset

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]

/-- Load of bin `b` under assignment `f` of items to bins. -/
noncomputable def load (size : ι → ℝ) (f : ι → β) (b : β) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = b), size i

theorem sum_load (size : ι → ℝ) (f : ι → β) :
    ∑ b, load size f b = ∑ i, size i := by
  unfold load
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := f) (f := size)
    (fun i _ => Finset.mem_univ (f i))

/-- Volume bound: total size at most the number of bins. -/
theorem sum_le_card_of_packing (size : ι → ℝ) (f : ι → β)
    (h : ∀ b, load size f b ≤ 1) :
    ∑ i, size i ≤ Fintype.card β := by
  rw [← sum_load size f]
  calc ∑ b, load size f b ≤ ∑ _b : β, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ => h b
    _ = Fintype.card β := by simp

/-- Two items above `1 / 2` cannot share a bin. -/
theorem ne_of_large {x y : ℝ} (hx : 1 / 2 < x) (hy : 1 / 2 < y) :
    ¬ x + y ≤ 1 := by linarith

/-- Large items need distinct bins. -/
theorem card_large_le (size : ι → ℝ) (f : ι → β)
    (hsize : ∀ i, 0 ≤ size i)
    (h : ∀ b, load size f b ≤ 1) :
    (Finset.univ.filter (fun i => 1 / 2 < size i)).card ≤
      Fintype.card β := by
  classical
  -- `f` is injective on large items: two large items in one bin
  -- already exceed its capacity.
  have hinj : Set.InjOn f {i | 1 / 2 < size i} := by
    intro i hi j hj hij
    by_contra hne
    have hload := h (f i)
    have hsub : ({i, j} : Finset ι) ⊆
        Finset.univ.filter (fun k => f k = f i) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact hij.symm
    have hsum : size i + size j ≤ load size f (f i) := by
      unfold load
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => hsize k)
    have : (1 : ℝ) < size i + size j := by
      have hi' : 1 / 2 < size i := hi
      have hj' : 1 / 2 < size j := hj
      linarith
    linarith
  have := Finset.card_le_card_of_injOn f
    (s := Finset.univ.filter (fun i => 1 / 2 < size i))
    (t := Finset.univ)
    (fun i hi => Finset.mem_univ (f i))
    (fun i hi j hj hij => hinj
      (by simpa using (Finset.mem_filter.mp hi).2)
      (by simpa using (Finset.mem_filter.mp hj).2) hij)
  simpa using this

/-- Three items of size at most `1 / 3` fit in one bin. -/
theorem three_small_fit {x y z : ℝ} (hx : x ≤ 1 / 3)
    (hy : y ≤ 1 / 3) (hz : z ≤ 1 / 3) : x + y + z ≤ 1 := by
  linarith

/-- A complementary pair fills a bin exactly. -/
theorem complementary_pair {x : ℝ} : x + (1 - x) = 1 := by ring

/-- Some bin carries at least the average load. -/
theorem exists_load_ge_average (size : ι → ℝ) (f : ι → β)
    [Nonempty β] :
    ∃ b, (∑ i, size i) / Fintype.card β ≤ load size f b := by
  by_contra hcon
  push Not at hcon
  have hcard : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ b, load size f b <
      ∑ _b : β, (∑ i, size i) / Fintype.card β :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun b _ => hcon b)
  rw [sum_load] at hsum
  simp [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [mul_div_cancel₀ _ (ne_of_gt hcard)] at hsum
  exact lt_irrefl _ hsum

/-- Some bin carries at most the average load. -/
theorem exists_load_le_average (size : ι → ℝ) (f : ι → β)
    [Nonempty β] :
    ∃ b, load size f b ≤ (∑ i, size i) / Fintype.card β := by
  by_contra hcon
  push Not at hcon
  have hcard : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ _b : β, (∑ i, size i) / Fintype.card β <
      ∑ b, load size f b :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun b _ => hcon b)
  rw [sum_load] at hsum
  simp [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [mul_div_cancel₀ _ (ne_of_gt hcard)] at hsum
  exact lt_irrefl _ hsum

/-- Half-full shadow: all but one bin more than half full
bounds the bin count by twice the total size plus one. -/
theorem card_lt_two_mul_add_one {m : ℕ} {total : ℝ}
    (h : (m : ℝ) - 1 < 2 * total) :
    (m : ℝ) < 2 * total + 1 := by linarith

/-- Two-thirds shadow of the `3 / 2` scale: if the total size
is at least `2 / 3` of all but `k` bins, the bin count is at
most `3 / 2` times the total size plus `k`. -/
theorem card_le_three_halves {m k : ℕ} {total : ℝ}
    (h : 2 / 3 * ((m : ℝ) - k) ≤ total) :
    (m : ℝ) ≤ 3 / 2 * total + k := by linarith

/-- Remaining space after placing an item of size `x` in a bin
with remaining space `r`. -/
def remainingAfter (r x : ℝ) : ℝ := r - x

/-- A Best Fit choice: a feasible bin whose remaining space is
no larger than that of any other feasible bin. -/
def IsBestFitChoice (rem : β → ℝ) (x : ℝ) (b : β) : Prop :=
  x ≤ rem b ∧ ∀ c, x ≤ rem c → rem b ≤ rem c

omit [Fintype β] [DecidableEq β] in
theorem bestFit_le_of_feasible {rem : β → ℝ} {x : ℝ} {b c : β}
    (hb : IsBestFitChoice rem x b) (hc : x ≤ rem c) :
    rem b ≤ rem c := hb.2 c hc

omit [Fintype β] [DecidableEq β] in
theorem bestFit_remaining_le {rem : β → ℝ} {x : ℝ} {b c : β}
    (hb : IsBestFitChoice rem x b) (hc : x ≤ rem c) :
    remainingAfter (rem b) x ≤ remainingAfter (rem c) x := by
  unfold remainingAfter
  have := hb.2 c hc
  linarith

omit [Fintype β] [DecidableEq β] in
theorem bestFit_remaining_nonneg {rem : β → ℝ} {x : ℝ} {b : β}
    (hb : IsBestFitChoice rem x b) :
    0 ≤ remainingAfter (rem b) x := by
  unfold remainingAfter
  linarith [hb.1]

omit [DecidableEq β] in
/-- If an item fits in some existing bin, a Best Fit choice
exists among finitely many bins and no new bin is needed. -/
theorem exists_bestFitChoice {rem : β → ℝ} {x : ℝ}
    (h : ∃ b, x ≤ rem b) : ∃ b, IsBestFitChoice rem x b := by
  classical
  obtain ⟨b₀, hb₀⟩ := h
  let s := Finset.univ.filter (fun b => x ≤ rem b)
  have hs : s.Nonempty := ⟨b₀, by simp [s, hb₀]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s rem hs
  refine ⟨b, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hb).2
  · intro c hc
    exact hmin c (by simp [s, hc])

/-- Permuting arrival order preserves total size. -/
theorem sum_perm (size : ι → ℝ) (σ : Equiv.Perm ι) :
    ∑ i, size (σ i) = ∑ i, size i :=
  Equiv.sum_comp σ size

/-- Permuting arrival order preserves the large-item count. -/
theorem card_large_perm (size : ι → ℝ) (σ : Equiv.Perm ι) :
    (Finset.univ.filter (fun i => 1 / 2 < size (σ i))).card =
      (Finset.univ.filter (fun i => 1 / 2 < size i)).card := by
  classical
  exact Finset.card_bij (fun i _ => σ i)
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi)
    (fun i _ j _ hij => σ.injective hij)
    (fun j hj => ⟨σ.symm j, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj, by simp⟩)

/-- Catalogue window arithmetic. -/
theorem constants_window :
    (1.15582656 : ℝ) < 1.16 ∧ (1.49 : ℝ) < 3 / 2 - 10 ^ (-10 : ℤ) ∧
      (1.16 : ℝ) < 1.49 := by
  norm_num

theorem main_subcase (size : ι → ℝ) (f : ι → β)
    (hsize : ∀ i, 0 ≤ size i)
    (h : ∀ b, load size f b ≤ 1) :
    ∑ i, size i ≤ Fintype.card β ∧
      (Finset.univ.filter (fun i => 1 / 2 < size i)).card ≤
        Fintype.card β ∧
      (1.15582656 : ℝ) < 1.49 ∧ (1.49 : ℝ) < 3 / 2 := by
  refine ⟨sum_le_card_of_packing size f h,
    card_large_le size f hsize h, by norm_num, by norm_num⟩

#print axioms sum_load
#print axioms sum_le_card_of_packing
#print axioms ne_of_large
#print axioms card_large_le
#print axioms three_small_fit
#print axioms complementary_pair
#print axioms exists_load_ge_average
#print axioms exists_load_le_average
#print axioms card_lt_two_mul_add_one
#print axioms card_le_three_halves
#print axioms bestFit_le_of_feasible
#print axioms bestFit_remaining_le
#print axioms bestFit_remaining_nonneg
#print axioms exists_bestFitChoice
#print axioms sum_perm
#print axioms card_large_perm
#print axioms constants_window
#print axioms main_subcase

end BestFitSubcases
