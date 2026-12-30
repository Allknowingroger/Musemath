import Mathlib.Tactic

/-!
# Deterministic Exact Matching — subcases (non-progress)

Stated problem: deterministic polynomial-time Exact Matching (given a
graph with red edges and `k`, decide whether a perfect matching with
exactly `k` red edges exists).  This file uses its own explicit
definitions (the bipartite/permutation model) and is **not** claimed
as a proof of the posed target: no deterministic algorithm, running
time bound, or hardness result is given.  Known from the statement:
randomised polynomial time since Mulmuley–Vazirani–Vazirani (1987).

What is proved is the elementary landscape.  A perfect matching of the
complete bipartite graph is a permutation `σ` of `Fin m`, and
`redCount red σ` counts rows `i` whose matched edge `(i, σ i)` is red.
The count is at most `m`, red plus blue counts sum to `m`, swapping
the colours complements the count, the extremal counts `0` and `m`
force every matched edge blue (resp. red), the count is monotone in
the red set and invariant under relabelling rows or columns, minima
and maxima over permutations exist, and achievable counts need not
form an interval: already at `m = 2` counts `0` and `2` can occur
with `1` impossible (the gap that defeats naive interpolation).

Genuine attempt (side probes, not formalised, exact98_search.py):
exhaustive `n = 4` instances (729 graph/colouring pairs, 604 with a
perfect matching) had 36 with a red-count gap; random graphs
`n = 10..16` had gaps in roughly a tenth of instances with a perfect
matching.  In the bipartite determinant, the coefficient of `x^k`
vanished despite matchings with `k` red edges in about a quarter to a
third of `(instance, k)` pairs tested (`m = 4, 5, 6`), so signed
counting alone cannot decide the question.  No deterministic
isolation scheme and no lower bound were found.
-/

namespace ExactMatchingSubcases

open Finset

variable {m : ℕ} (red : Fin m → Fin m → Bool) (σ : Equiv.Perm (Fin m))

/-- Number of red edges in the perfect matching given by `σ`. -/
def redCount : ℕ :=
  (univ.filter fun i => red i (σ i) = true).card

theorem redCount_le : redCount red σ ≤ m := by
  unfold redCount
  exact (card_filter_le _ _).trans_eq (by simp)

theorem redCount_add_blue :
    redCount red σ +
      (univ.filter fun i => ¬ red i (σ i) = true).card = m := by
  unfold redCount
  rw [card_filter_add_card_filter_not]
  simp

theorem redCount_not :
    redCount (fun i j => !red i j) σ = m - redCount red σ := by
  have h := redCount_add_blue red σ
  have h2 : redCount (fun i j => !red i j) σ =
      (univ.filter fun i => ¬ red i (σ i) = true).card := by
    unfold redCount
    congr 1
    ext i
    simp
  omega

theorem redCount_const_true :
    redCount (fun _ _ => true) σ = m := by
  unfold redCount
  simp

theorem redCount_const_false :
    redCount (fun _ _ => false) σ = 0 := by
  unfold redCount
  simp

theorem redCount_eq_card_of_forall (h : ∀ i, red i (σ i) = true) :
    redCount red σ = m := by
  unfold redCount
  rw [filter_true_of_mem (fun i _ => h i)]
  simp

theorem redCount_eq_zero_of_forall (h : ∀ i, red i (σ i) = false) :
    redCount red σ = 0 := by
  unfold redCount
  rw [filter_false_of_mem]
  · simp
  · intro i _
    rw [h i]
    simp

theorem forall_of_redCount_eq_card (h : redCount red σ = m) :
    ∀ i, red i (σ i) = true := by
  intro i
  by_contra hi
  have hle : redCount red σ ≤ m - 1 ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      unfold redCount
      have : univ.filter (fun i => red i (σ i) = true) ⊂ univ := by
        rw [ssubset_iff_subset_ne]
        constructor
        · exact filter_subset _ _
        · intro hcon
          have : i ∈ univ.filter (fun i => red i (σ i) = true) := by
            rw [hcon]; exact mem_univ i
          simp at this
          exact hi this
      have := card_lt_card this
      simp at this
      omega
  rcases hle with hle | hm
  · rw [h] at hle; have hi2 := i.2; omega
  · exact absurd i.2 (by simp [hm])

theorem forall_false_of_redCount_eq_zero (h : redCount red σ = 0) :
    ∀ i, red i (σ i) = false := by
  intro i
  by_contra hi
  have htrue : red i (σ i) = true := by
    cases h : red i (σ i) with
    | false => exact absurd h hi
    | true => rfl
  have : i ∈ univ.filter (fun i => red i (σ i) = true) := by
    simp only [mem_filter, mem_univ, true_and]
    exact htrue
  unfold redCount at h
  rw [card_eq_zero] at h
  rw [h] at this
  simp at this

theorem redCount_mono {red' : Fin m → Fin m → Bool}
    (h : ∀ i j, red i j = true → red' i j = true) :
    redCount red σ ≤ redCount red' σ := by
  unfold redCount
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact h i (σ i) hi

theorem redCount_col_reindex (τ : Equiv.Perm (Fin m)) :
    redCount (fun i j => red i (τ j)) (σ.trans τ.symm) =
      redCount red σ := by
  unfold redCount
  congr 1
  ext i
  simp

theorem redCount_row_reindex (τ : Equiv.Perm (Fin m)) :
    redCount (fun i j => red (τ i) j) (τ.trans σ) =
      redCount red σ := by
  unfold redCount
  apply card_bij (fun i _ => τ i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact τ.injective hij
  · intro j hj
    refine ⟨τ.symm j, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simpa using hj

theorem exists_min_redCount :
    ∃ σ : Equiv.Perm (Fin m), ∀ τ, redCount red σ ≤ redCount red τ := by
  obtain ⟨σ, -, hσ⟩ := univ.exists_min_image (redCount red)
    ⟨1, mem_univ 1⟩
  exact ⟨σ, fun τ => hσ τ (mem_univ τ)⟩

theorem exists_max_redCount :
    ∃ σ : Equiv.Perm (Fin m), ∀ τ, redCount red τ ≤ redCount red σ := by
  obtain ⟨σ, -, hσ⟩ := univ.exists_max_image (redCount red)
    ⟨1, mem_univ 1⟩
  exact ⟨σ, fun τ => hσ τ (mem_univ τ)⟩

theorem achievable_le {k : ℕ} (h : ∃ σ, redCount red σ = k) : k ≤ m := by
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ]
  exact redCount_le red σ

/-- Achievable red counts need not form an interval: at `m = 2` the
counts `0` and `2` occur but `1` does not. -/
theorem gap_example :
    ∃ red : Fin 2 → Fin 2 → Bool,
      (∃ σ, redCount red σ = 0) ∧ (∃ σ, redCount red σ = 2) ∧
        ¬ ∃ σ, redCount red σ = 1 := by
  refine ⟨fun i j => i ≠ j, ⟨1, ?_⟩, ⟨Equiv.swap 0 1, ?_⟩, ?_⟩ <;>
    decide +kernel

theorem main_subcase :
    (∀ σ, redCount red σ ≤ m) ∧
    (∀ σ, redCount (fun i j => !red i j) σ = m - redCount red σ) ∧
    (∃ σ, ∀ τ, redCount red σ ≤ redCount red τ) ∧
    (∃ σ, ∀ τ, redCount red τ ≤ redCount red σ) :=
  ⟨fun σ => redCount_le red σ, fun σ => redCount_not red σ,
   exists_min_redCount red, exists_max_redCount red⟩

#print axioms redCount_le
#print axioms redCount_add_blue
#print axioms redCount_not
#print axioms redCount_const_true
#print axioms redCount_const_false
#print axioms redCount_eq_card_of_forall
#print axioms redCount_eq_zero_of_forall
#print axioms forall_of_redCount_eq_card
#print axioms forall_false_of_redCount_eq_zero
#print axioms redCount_mono
#print axioms redCount_col_reindex
#print axioms redCount_row_reindex
#print axioms exists_min_redCount
#print axioms exists_max_redCount
#print axioms achievable_le
#print axioms gap_example
#print axioms main_subcase

end ExactMatchingSubcases
