import Mathlib.Tactic

/-!
# greedy-superstring-ratio — subcases (explicitly non-progress)

The posed target is to improve either bound (between 2.4 and 3)
for the greedy superstring algorithm.  Nothing here improves
either bound in general.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target under any
upstream definitions.

Proved here, explicitly non-progress:
* merge length formula and trivial length bounds
  (`length_merge`, `length_merge_le_add`,
  `length_merge_le_two_mul_max`);
* folding merges never exceeds the sum of lengths
  (`length_foldMerge_le`);
* an explicit five-string family (letters `0`/`1`) with a
  greedy merge order (each merge at overlap 5, the maximum
  initial overlap) giving length 15, while another merge
  order gives length 10, ratio `3 / 2`
  (`example_greedy_length`, `example_opt_length`,
  `example_ratio`, `example_max_overlap`).
-/

namespace GreedySuperstringSubcases

variable {α : Type*} [DecidableEq α]

/-- Longest overlap of `a` into `b`: the largest `k` such that
the length-`k` suffix of `a` is the length-`k` prefix of `b`. -/
def ov (a b : List α) : ℕ :=
  ((List.range (min a.length b.length + 1)).filter
    fun k => a.drop (a.length - k) = b.take k).foldr max 0

/-- Merge `a` and `b` at their longest overlap. -/
def merge (a b : List α) : List α := a ++ b.drop (ov a b)

/-- Fold merges left to right over a list of strings. -/
def foldMerge (l : List (List α)) : List α := l.foldl merge []

theorem foldr_max_le {l : List ℕ} {m : ℕ}
    (h : ∀ k ∈ l, k ≤ m) : l.foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons]
    exact max_le (h k (by simp))
      (ih fun x hx => h x (List.mem_cons_of_mem k hx))

theorem ov_le_length_right (a b : List α) : ov a b ≤ b.length := by
  apply foldr_max_le
  intro k hk
  simp only [List.mem_filter, List.mem_range] at hk
  omega

theorem ov_le_length_left (a b : List α) : ov a b ≤ a.length := by
  apply foldr_max_le
  intro k hk
  simp only [List.mem_filter, List.mem_range] at hk
  omega

theorem length_merge (a b : List α) :
    (merge a b).length = a.length + b.length - ov a b := by
  have h := ov_le_length_right a b
  simp [merge, List.length_drop]
  omega

theorem length_merge_le_add (a b : List α) :
    (merge a b).length ≤ a.length + b.length := by
  rw [length_merge]; omega

theorem length_merge_le_two_mul_max (a b : List α) :
    (merge a b).length ≤ 2 * max a.length b.length := by
  have h := length_merge_le_add a b
  omega

theorem length_foldl_merge_le (acc : List α) (l : List (List α)) :
    (l.foldl merge acc).length
      ≤ acc.length + (l.map List.length).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (acc := merge acc a)
    have h2 := length_merge_le_add acc a
    omega

theorem length_foldMerge_le (l : List (List α)) :
    (foldMerge l).length ≤ (l.map List.length).sum := by
  have h := length_foldl_merge_le ([] : List α) l
  simpa [foldMerge] using h

/-- The five explicit strings, letters `0` and `1`:
`aaabab, ababab, bababa, aababa, ababaa` with `a = 0`, `b = 1`. -/
def exampleStrings : List (List ℕ) :=
  [[0,0,0,1,0,1], [0,1,0,1,0,1], [1,0,1,0,1,0],
   [0,0,1,0,1,0], [0,1,0,1,0,0]]

theorem example_max_overlap :
    ∀ a ∈ exampleStrings, ∀ b ∈ exampleStrings, a ≠ b →
      ov a b ≤ 5 := by decide

theorem example_some_overlap_five :
    ov [0,0,0,1,0,1] [0,0,1,0,1,0] = 5 := by decide

/-- A greedy order, each merge at the maximum available
overlap (5, then 5 and 5 in parallel branches, finally 0
the only option), giving length 15. -/
theorem example_greedy_length :
    (merge (merge (merge [0,0,0,1,0,1] [0,0,1,0,1,0])
      [0,1,0,1,0,0])
      (merge [1,0,1,0,1,0] [0,1,0,1,0,1])).length = 15 := by
  decide

theorem example_opt_length :
    (foldMerge [[0,0,0,1,0,1], [0,0,1,0,1,0], [0,1,0,1,0,1],
      [1,0,1,0,1,0], [0,1,0,1,0,0]]).length = 10 := by decide

theorem example_ratio : (15 : ℚ) / 10 = 3 / 2 := by norm_num

theorem main_subcase :
    (∀ a b : List α,
      (merge a b).length ≤ 2 * max a.length b.length) ∧
    (∀ l : List (List α),
      (foldMerge l).length ≤ (l.map List.length).sum) :=
  ⟨length_merge_le_two_mul_max, length_foldMerge_le⟩

#print axioms length_merge
#print axioms length_merge_le_two_mul_max
#print axioms length_foldMerge_le
#print axioms example_max_overlap
#print axioms example_greedy_length
#print axioms example_opt_length
#print axioms main_subcase

end GreedySuperstringSubcases
