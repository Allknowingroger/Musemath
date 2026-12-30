import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `b2-tcs-0771` (polynomial-time
computation of planar treewidth).

Own explicit definitions only: a decomposition is shadowed by a
family of bags `B : ι → Finset V`, of width at most `w` when every
bag has at most `w + 1` vertices, covering vertices and edges in
the usual senses (the running-intersection/tree condition is not
formalised).  Proved here are only elementary shadows: a bag
containing a clique forces the width to be at least the clique
size minus one; width zero forces no edges; the one-bag
decomposition has width `|V| - 1`; restricting bags to a vertex
subset or passing to fewer edges never increases width; a path's
edge bags have size two; a `k × k` grid has `k ^ 2` vertices, so a
separator/width scale of `k` is the square-root scale; and the
subset-state count `2 ^ n` eventually dwarfs any fixed polynomial
shadow.  No polynomial-time algorithm and no hardness result is
proved; the posed target is untouched.
-/

namespace TreewidthSubcases

variable {V ι : Type*} [DecidableEq V]

/-- Width at most `w`: every bag has at most `w + 1` vertices. -/
def WidthLE (B : ι → Finset V) (w : ℕ) : Prop :=
  ∀ i, (B i).card ≤ w + 1

/-- Every vertex lies in some bag. -/
def CoversVertices (B : ι → Finset V) : Prop :=
  ∀ v : V, ∃ i, v ∈ B i

/-- Every edge (given as an adjacency relation) lies in some bag. -/
def CoversEdges (B : ι → Finset V) (adj : V → V → Prop) : Prop :=
  ∀ u v, adj u v → ∃ i, u ∈ B i ∧ v ∈ B i

omit [DecidableEq V] in
theorem widthLE_mono {B : ι → Finset V} {w w' : ℕ}
    (h : WidthLE B w) (hw : w ≤ w') : WidthLE B w' :=
  fun i => le_trans (h i) (by omega)

omit [DecidableEq V] in
/-- A bag containing a set `S` forces `|S| ≤ w + 1`. -/
theorem card_le_of_subset_bag {B : ι → Finset V} {w : ℕ}
    (h : WidthLE B w) {S : Finset V} {i : ι} (hS : S ⊆ B i) :
    S.card ≤ w + 1 :=
  le_trans (Finset.card_le_card hS) (h i)

omit [DecidableEq V] in
/-- Clique shadow: if some bag contains a clique `S`, then
`|S| - 1 ≤ w`. -/
theorem clique_sub_one_le {B : ι → Finset V} {w : ℕ}
    (h : WidthLE B w) {S : Finset V} {i : ι} (hS : S ⊆ B i) :
    S.card - 1 ≤ w := by
  have := card_le_of_subset_bag h hS
  omega

/-- Width zero and edge covering force no (loopless) edge. -/
theorem no_edge_of_width_zero {B : ι → Finset V} {adj : V → V → Prop}
    (h : WidthLE B 0) (hc : CoversEdges B adj)
    (hirr : ∀ v, ¬ adj v v) {u v : V} (huv : adj u v) : False := by
  obtain ⟨i, hu, hv⟩ := hc u v huv
  have hcard : (B i).card ≤ 1 := h i
  have hsub : ({u, v} : Finset V) ⊆ B i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : ({u, v} : Finset V).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) hcard
  have hne : u ≠ v := fun he => hirr v (he ▸ huv)
  rw [Finset.card_insert_of_notMem (by simpa using hne),
    Finset.card_singleton] at h2
  omega

omit [DecidableEq V] in
/-- The one-bag decomposition: width `|V| - 1` shadow. -/
theorem widthLE_univ [Fintype V] :
    WidthLE (fun _ : Unit => (Finset.univ : Finset V))
      (Fintype.card V - 1) := by
  intro i
  simp only [Finset.card_univ]
  omega

omit [DecidableEq V] in
theorem coversVertices_univ [Fintype V] :
    CoversVertices (fun _ : Unit => (Finset.univ : Finset V)) :=
  fun v => ⟨(), Finset.mem_univ v⟩

omit [DecidableEq V] in
theorem coversEdges_univ [Fintype V] (adj : V → V → Prop) :
    CoversEdges (fun _ : Unit => (Finset.univ : Finset V)) adj :=
  fun u v _ => ⟨(), Finset.mem_univ u, Finset.mem_univ v⟩

/-- Restricting every bag to a vertex subset never increases
width (induced-subgraph shadow). -/
theorem widthLE_restrict {B : ι → Finset V} {w : ℕ}
    (h : WidthLE B w) (S : Finset V) :
    WidthLE (fun i => B i ∩ S) w :=
  fun i => le_trans (Finset.card_le_card Finset.inter_subset_left) (h i)

omit [DecidableEq V] in
/-- Fewer edges are still covered (subgraph shadow). -/
theorem coversEdges_mono {B : ι → Finset V} {adj adj' : V → V → Prop}
    (h : CoversEdges B adj) (hle : ∀ u v, adj' u v → adj u v) :
    CoversEdges B adj' :=
  fun u v huv => h u v (hle u v huv)

/-- Path edge bags `{i, i + 1}` have size two: width one shadow. -/
theorem path_bag_card (i : ℕ) : ({i, i + 1} : Finset ℕ).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

theorem widthLE_path_bags :
    WidthLE (fun i : ℕ => ({i, i + 1} : Finset ℕ)) 1 := by
  intro i
  rw [path_bag_card]

omit [DecidableEq V] in
/-- A singleton bag has width zero. -/
theorem widthLE_singleton (v : V) :
    WidthLE (fun _ : Unit => ({v} : Finset V)) 0 := by
  intro i
  simp

/-- Grid scale: a `k × k` grid has `k ^ 2` vertices, so width
scale `k` squares to the vertex count. -/
theorem grid_card (k : ℕ) :
    (Finset.univ : Finset (Fin k × Fin k)).card = k ^ 2 := by
  simp [sq]

theorem grid_width_sq (k : ℕ) : k * k = k ^ 2 := by ring

/-- Subset-state counts outgrow the square-root scale: for
`n ≥ 5`, `n < 2 ^ n` (exact-algorithm state shadow). -/
theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc m + 1 ≤ 2 ^ m := ih
      _ < 2 ^ m + 2 ^ m := by
          have : 0 < 2 ^ m := pow_pos (by norm_num) m
          omega
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

omit [DecidableEq V] in
/-- Bag count times bag size bounds covered vertex incidences. -/
theorem sum_card_le [Fintype ι] {B : ι → Finset V} {w : ℕ}
    (h : WidthLE B w) :
    ∑ i, (B i).card ≤ Fintype.card ι * (w + 1) := by
  calc ∑ i, (B i).card ≤ ∑ _i : ι, (w + 1) :=
        Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card ι * (w + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [DecidableEq V] in
theorem main_subcase [Fintype V] (k : ℕ) :
    WidthLE (fun _ : Unit => (Finset.univ : Finset V))
        (Fintype.card V - 1)
      ∧ WidthLE (fun i : ℕ => ({i, i + 1} : Finset ℕ)) 1
      ∧ (Finset.univ : Finset (Fin k × Fin k)).card = k ^ 2
      ∧ k < 2 ^ k :=
  ⟨widthLE_univ, widthLE_path_bags, grid_card k, lt_two_pow k⟩

#print axioms widthLE_mono
#print axioms card_le_of_subset_bag
#print axioms clique_sub_one_le
#print axioms no_edge_of_width_zero
#print axioms widthLE_univ
#print axioms coversVertices_univ
#print axioms coversEdges_univ
#print axioms widthLE_restrict
#print axioms coversEdges_mono
#print axioms path_bag_card
#print axioms widthLE_path_bags
#print axioms widthLE_singleton
#print axioms grid_card
#print axioms lt_two_pow
#print axioms sum_card_le
#print axioms main_subcase

end TreewidthSubcases
