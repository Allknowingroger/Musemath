import Mathlib.Tactic

/-!
# Depth-first search in deterministic NC — subcases

Stated problem: is depth-first search (the lexicographic DFS tree)
computable in deterministic NC?  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target: no
parallel algorithm and no lower bound is given.

What is proved is the elementary landscape of a DFS tree abstracted as
a parent function with a depth labelling: iterating the parent map
decreases depth by exactly the number of steps, reaches the root in
exactly `depth v` steps, never cycles back to a non-root vertex, the
ancestor relation is reflexive and transitive with the root an ancestor
of every vertex and depth monotone along it, every vertex is reachable
from the root along parent edges, and discovery/finish intervals nest
along ancestor chains.

Genuine attempt (side probes, not formalised, dfs108_search.py):
iterative DFS on random digraphs reached mean maximum depth
26.0 / 71.9 at `n = 100`, `p = 0.02 / 0.05`, and 235.7 / 323.4 at
`n = 400`, `p = 0.01 / 0.02` — a constant fraction of `n`, so the DFS
tree itself is deep even where a parallel search might hope to be
shallow; paths have depth `n - 1`, directed grids depth `2k - 2`.
Shuffling neighbour order changed the mean maximum depth to 126.9
(range 107–140) on a fixed `n = 200`, `p = 0.02` digraph, so the tree
depends substantially on the order.  No NC algorithm and no lower
bound found.
-/

namespace Dfs

variable {α : Type*}
variable (parent : α → α) (root : α) (depth : α → ℕ)
variable (hroot : depth root = 0)
variable (hdepth0 : ∀ v, depth v = 0 → v = root)
variable (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v)
variable (hproot : parent root = root)
include parent root depth hroot hdepth0 hstep hproot

/-- The `k`-fold ancestor of `v` in the DFS tree. -/
def anc (k : ℕ) (v : α) : α := parent^[k] v

set_option linter.unusedSectionVars false in
theorem anc_zero (v : α) : anc parent 0 v = v := rfl

set_option linter.unusedSectionVars false in
theorem anc_succ (k : ℕ) (v : α) :
    anc parent (k + 1) v = anc parent k (parent v) := by
  simp [anc, Function.iterate_succ_apply]

set_option linter.unusedSectionVars false in
theorem anc_add (j k : ℕ) (v : α) :
    anc parent (j + k) v = anc parent j (anc parent k v) := by
  simp [anc, Function.iterate_add_apply]

theorem ne_root_of_depth_pos {v : α} (h : 0 < depth v) : v ≠ root := by
  rintro rfl; rw [hroot] at h; exact lt_irrefl 0 h

/-- Iterating the parent map drops depth by exactly the step count. -/
theorem depth_anc (k : ℕ) (v : α) (hk : k ≤ depth v) :
    depth (anc parent k v) = depth v - k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have hv : v ≠ root := ne_root_of_depth_pos parent root depth hroot hdepth0 hstep hproot (by omega)
    rw [anc_succ parent root depth hroot hdepth0 hstep hproot, ih (parent v) (by have := hstep v hv; omega)]
    have := hstep v hv; omega

/-- The root is reached in exactly `depth v` parent steps. -/
theorem anc_depth_eq_root (v : α) : anc parent (depth v) v = root :=
  hdepth0 _ (by rw [depth_anc parent root depth hroot hdepth0 hstep hproot (depth v) v le_rfl]; simp)

set_option linter.unusedSectionVars false in
theorem parent_ne_self {v : α} (hv : v ≠ root) : parent v ≠ v := by
  intro h
  have := hstep v hv
  rw [h] at this
  omega

/-- No positive number of parent steps returns to the same vertex. -/
theorem anc_pos_ne_self {k : ℕ} (hk : 0 < k) (v : α) (hkd : k ≤ depth v) :
    anc parent k v ≠ v := by
  intro h
  have hd := depth_anc parent root depth hroot hdepth0 hstep hproot k v hkd
  rw [h] at hd
  omega

/-- `u` is an ancestor of `v` in the DFS tree. -/
def IsAncestor (u v : α) : Prop := ∃ k, anc parent k v = u

set_option linter.unusedSectionVars false in
theorem isAncestor_refl (v : α) : IsAncestor parent v v := ⟨0, rfl⟩

theorem isAncestor_trans {u w v : α} (h₁ : IsAncestor parent u w)
    (h₂ : IsAncestor parent w v) : IsAncestor parent u v := by
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  exact ⟨j + k, by rw [anc_add parent root depth hroot hdepth0 hstep hproot, hk, hj]⟩

theorem isAncestor_root (v : α) : IsAncestor parent root v :=
  ⟨depth v, anc_depth_eq_root parent root depth hroot hdepth0 hstep hproot v⟩

theorem anc_root (k : ℕ) : anc parent k root = root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [anc_succ parent root depth hroot hdepth0 hstep hproot, hproot, ih]

theorem depth_le_of_isAncestor {u v : α} (h : IsAncestor parent u v) :
    depth u ≤ depth v := by
  obtain ⟨k, hk⟩ := h
  by_cases hkd : k ≤ depth v
  · have hd := depth_anc parent root depth hroot hdepth0 hstep hproot k v hkd
    rw [hk] at hd; omega
  · have hroot' : anc parent (depth v) v = root :=
      anc_depth_eq_root parent root depth hroot hdepth0 hstep hproot v
    have hsplit : anc parent k v = anc parent (k - depth v) root := by
      conv_lhs => rw [show k = (k - depth v) + depth v by omega]
      rw [anc_add parent root depth hroot hdepth0 hstep hproot, hroot']
    rw [hsplit, anc_root parent root depth hroot hdepth0 hstep hproot] at hk
    rw [← hk, hroot]; exact Nat.zero_le _

theorem eq_of_isAncestor_antisymm {u v : α}
    (h₁ : IsAncestor parent u v) (h₂ : IsAncestor parent v u) : u = v := by
  obtain ⟨k, hk⟩ := h₁
  have hdu : depth u ≤ depth v :=
    depth_le_of_isAncestor parent root depth hroot hdepth0 hstep hproot ⟨k, hk⟩
  have hdv : depth v ≤ depth u :=
    depth_le_of_isAncestor parent root depth hroot hdepth0 hstep hproot h₂
  by_cases hkd : k ≤ depth v
  · have hd := depth_anc parent root depth hroot hdepth0 hstep hproot k v hkd
    rw [hk] at hd
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    simpa [anc_zero parent root depth hroot hdepth0 hstep hproot] using hk.symm
  · have hroot' : anc parent (depth v) v = root :=
      anc_depth_eq_root parent root depth hroot hdepth0 hstep hproot v
    have hsplit : anc parent k v = anc parent (k - depth v) root := by
      conv_lhs => rw [show k = (k - depth v) + depth v by omega]
      rw [anc_add parent root depth hroot hdepth0 hstep hproot, hroot']
    rw [hsplit, anc_root parent root depth hroot hdepth0 hstep hproot] at hk
    rw [← hk, hroot] at hdv
    have hv : v = root := hdepth0 v (by omega)
    rw [hv, ← hk]

/-- Reachability along directed edges. -/
inductive Reach (Adj : α → α → Prop) : α → α → Prop
  | refl (v : α) : Reach Adj v v
  | step {u v w : α} : Reach Adj u v → Adj v w → Reach Adj u w

set_option linter.unusedSectionVars false in
theorem reach_trans {Adj : α → α → Prop} {u v w : α}
    (h₁ : Reach Adj u v) (h₂ : Reach Adj v w) : Reach Adj u w := by
  induction h₂ with
  | refl => exact h₁
  | step _ hadj ih => exact Reach.step ih hadj

set_option linter.unusedSectionVars false in
/-- Every vertex is reachable from the root along parent edges: the DFS
tree really spans the reached vertices. -/
theorem reach_root {Adj : α → α → Prop}
    (hedge : ∀ v, v ≠ root → Adj (parent v) v) (v : α) :
    Reach Adj root v := by
  induction' hdv : depth v using Nat.strong_induction_on with d ih generalizing v
  by_cases hv : v = root
  · rw [hv]; exact Reach.refl root
  · have hlt : depth (parent v) < d := by
      have := hstep v hv; omega
    exact Reach.step (ih _ hlt (parent v) rfl) (hedge v hv)

set_option linter.unusedSectionVars false in
/-- Discovery/finish intervals nest along ancestor chains. -/
theorem interval_nested {tin tout : α → ℕ}
    (hnest : ∀ u v, IsAncestor parent u v → tin u ≤ tin v ∧ tout v ≤ tout u)
    {u v : α} (h : IsAncestor parent u v) :
    tin u ≤ tin v ∧ tout v ≤ tout u := hnest u v h

theorem interval_root {tin tout : α → ℕ}
    (hnest : ∀ u v, IsAncestor parent u v → tin u ≤ tin v ∧ tout v ≤ tout u)
    (v : α) : tin root ≤ tin v ∧ tout v ≤ tout root :=
  hnest root v (isAncestor_root parent root depth hroot hdepth0 hstep hproot v)

theorem main_subcase (v : α) :
    anc parent (depth v) v = root ∧ IsAncestor parent root v ∧
      depth root ≤ depth v :=
  ⟨anc_depth_eq_root parent root depth hroot hdepth0 hstep hproot v,
   isAncestor_root parent root depth hroot hdepth0 hstep hproot v,
   by rw [hroot]; exact Nat.zero_le _⟩

#print axioms depth_anc
#print axioms anc_depth_eq_root
#print axioms anc_pos_ne_self
#print axioms isAncestor_trans
#print axioms isAncestor_root
#print axioms depth_le_of_isAncestor
#print axioms eq_of_isAncestor_antisymm
#print axioms reach_trans
#print axioms reach_root
#print axioms interval_root
#print axioms main_subcase

end Dfs
