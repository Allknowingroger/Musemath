import Mathlib.Tactic

/-!
Non-progress subcases for `e-topp77-zipper`, under own explicit
definitions.  The posed question -- zipper unfoldings of convex
polyhedra (catalogue known: the edge-restricted version is false
for some polyhedra; all 92 Johnson solids have Hamiltonian edge
unfoldings, Dec 2026) -- is untouched.  No unfolding theorem,
no non-overlap statement and no counterexample is proved.  What
is proved is only the elementary shadow: Euler cut-count
arithmetic for a dual spanning tree, Hamiltonian-path basics in
an abstract adjacency relation, complete-graph and successor
paths, explicit Hamiltonian paths for the cube, octahedron and
tetrahedron graphs, and scale arithmetic.
-/

namespace ZipperSubcases

open Finset

variable {α : Type*} {adj : α → α → Prop}

/-- A Hamiltonian path through a finset of vertices (faces, in the
dual-graph shadow), under an abstract adjacency relation. -/
def IsHamPath (adj : α → α → Prop) (s : Finset α) (l : List α) : Prop :=
  l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧ l.IsChain adj

theorem ham_nodup {s : Finset α} {l : List α} (h : IsHamPath adj s l) :
    l.Nodup := h.1

theorem ham_mem_iff {s : Finset α} {l : List α} (h : IsHamPath adj s l)
    (x : α) : x ∈ l ↔ x ∈ s := h.2.1 x

theorem ham_isChain {s : Finset α} {l : List α} (h : IsHamPath adj s l) :
    l.IsChain adj := h.2.2

theorem ham_length_eq_card [DecidableEq α] {s : Finset α} {l : List α}
    (h : IsHamPath adj s l) : l.length = s.card := by
  have h1 : l.toFinset = s := by
    ext x
    simp [h.2.1 x]
  rw [← h1, List.toFinset_card_of_nodup h.1]

/-- A Hamiltonian path on `F` faces has `F - 1` adjacencies. -/
theorem ham_adjacencies [DecidableEq α] {s : Finset α} {l : List α}
    (h : IsHamPath adj s l) : l.length - 1 = s.card - 1 := by
  rw [ham_length_eq_card h]

theorem path_tail {a : α} {l : List α} (h : (a :: l).IsChain adj) :
    l.IsChain adj :=
  List.isChain_of_isChain_cons h

theorem path_drop {l : List α} (h : l.IsChain adj) (k : ℕ) :
    (l.drop k).IsChain adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  have h1 := h (k + i) (by omega)
  simpa [List.getElem_drop, ← Nat.add_assoc] using h1

theorem path_take {l : List α} (h : l.IsChain adj) (k : ℕ) :
    (l.take k).IsChain adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  have h1 := h i (by omega)
  simpa [List.getElem_take] using h1

theorem path_map {β : Type*} (f : β → α) {l : List β}
    (h : l.IsChain (fun a b => adj (f a) (f b))) :
    (l.map f).IsChain adj := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton _
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

/-- In a complete graph every repetition-free list is a path. -/
theorem complete_isChain {l : List α} (h : l.Nodup) :
    l.IsChain (· ≠ ·) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton _
    | cons b t =>
      rw [List.nodup_cons] at h
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih ?_⟩
      · intro hab
        subst hab
        exact h.1 List.mem_cons_self
      · exact h.2

/-- Hence a complete graph has a Hamiltonian path through any
finset that a repetition-free list enumerates. -/
theorem complete_ham {s : Finset α} {l : List α} (hnd : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x ∈ s) : IsHamPath (· ≠ ·) s l :=
  ⟨hnd, hmem, complete_isChain hnd⟩

/-- The successor path `0, 1, ..., n - 1`. -/
theorem range_succ_isChain (n : ℕ) :
    (List.range n).IsChain (fun a b => b = a + 1) := by
  rw [List.range_eq_range']
  simpa using List.isChain_range' 0 n 1

/-- Euler arithmetic: `V + F = E + 2` gives `E = V + F - 2`. -/
theorem euler_edges {V E F : ℕ} (h : V + F = E + 2) :
    E = V + F - 2 := by omega

/-- Cutting along a dual spanning tree (`F - 1` cuts) leaves
`V - 1` uncut edges: a primal spanning tree, by Euler. -/
theorem uncut_eq_vertices_sub_one {V E F : ℕ} (h : V + F = E + 2)
    (hF : 1 ≤ F) : E - (F - 1) = V - 1 := by omega

theorem cut_add_uncut {V E F : ℕ} (h : V + F = E + 2)
    (hF : 1 ≤ F) (hV : 1 ≤ V) : (F - 1) + (V - 1) = E := by omega

/-- Cube graph adjacency: Hamming distance one on three bits. -/
def cubeAdj (i j : Fin 8) : Prop :=
  (i.val ^^^ j.val) = 1 ∨ (i.val ^^^ j.val) = 2 ∨ (i.val ^^^ j.val) = 4

theorem cube_ham :
    IsHamPath cubeAdj Finset.univ [0, 1, 3, 2, 6, 7, 5, 4] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro x
    fin_cases x <;> simp
  · simp [List.isChain_cons_cons, cubeAdj]

/-- Octahedron graph adjacency: distinct and not antipodal. -/
def octaAdj (i j : Fin 6) : Prop :=
  i ≠ j ∧ i.val / 2 ≠ j.val / 2

theorem octa_ham :
    IsHamPath octaAdj Finset.univ [0, 2, 4, 1, 3, 5] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro x
    fin_cases x <;> simp
  · simp [List.isChain_cons_cons, octaAdj]

theorem tetra_ham :
    IsHamPath (· ≠ · : Fin 4 → Fin 4 → Prop) Finset.univ [0, 1, 2, 3] := by
  refine ⟨by decide, ?_, complete_isChain (by decide)⟩
  intro x
  fin_cases x <;> simp

theorem factorial_le_pow_self : ∀ n : ℕ, Nat.factorial n ≤ n ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := factorial_le_pow_self (n + 1)
    rw [Nat.factorial_succ]
    calc (n + 2) * Nat.factorial (n + 1) ≤ (n + 2) * (n + 1) ^ (n + 1) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (n + 2) * (n + 2) ^ (n + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 2) ^ (n + 2) := by rw [pow_succ]; ring

/-- Cube numbers: `V = 8`, `F = 6`, `E = 12`, five dual-tree cuts,
seven uncut edges. -/
theorem scale_window :
    (8 : ℕ) + 6 = 12 + 2 ∧ 12 - (6 - 1) = 8 - 1 ∧ (6 - 1) + (8 - 1) = 12 := by
  norm_num

theorem main_subcase :
    IsHamPath cubeAdj Finset.univ [0, 1, 3, 2, 6, 7, 5, 4] ∧
    IsHamPath octaAdj Finset.univ [0, 2, 4, 1, 3, 5] ∧
    (12 : ℕ) - (6 - 1) = 8 - 1 :=
  ⟨cube_ham, octa_ham, by norm_num⟩

#print axioms ham_length_eq_card
#print axioms ham_adjacencies
#print axioms path_tail
#print axioms path_drop
#print axioms path_take
#print axioms path_map
#print axioms complete_isChain
#print axioms complete_ham
#print axioms range_succ_isChain
#print axioms euler_edges
#print axioms uncut_eq_vertices_sub_one
#print axioms cut_add_uncut
#print axioms cube_ham
#print axioms octa_ham
#print axioms tetra_ham
#print axioms factorial_le_pow_self
#print axioms scale_window
#print axioms main_subcase

end ZipperSubcases
