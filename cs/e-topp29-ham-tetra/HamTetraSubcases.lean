import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hamiltonian tetrahedralizations — subcases (explicitly non-progress)

Stated problem: can every convex polytope in `ℝ³` be tetrahedralized
using only its vertices so that the dual graph (tetrahedra adjacent
via common triangles) has a Hamiltonian path?

This file uses its own explicit definitions (an abstract dual graph,
Hamiltonian paths as nodup adjacent lists, face-count arithmetic).
It is **not** claimed as a proof of the posed target: the general
convex-polytope question is untouched.

Genuine attempt (side probes, not formalised): Delaunay and pulling
(fan) tetrahedralizations of random points on a sphere and
antiprism-like point sets were checked for Hamiltonian paths in
their dual graphs; no counterexample tetrahedralization and no
general construction was found (details in the README).
-/

namespace HamTetraSubcases

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {l : List V}

/-- A Hamiltonian path: a nodup list of adjacent vertices covering
every vertex. -/
def HamPath (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ ∀ v : V, v ∈ l

theorem hamPath_length [Fintype V] [DecidableEq V] (h : HamPath G l) : l.length = Fintype.card V := by
  have h1 : l.toFinset = Finset.univ := by
    ext v
    simp [h.2.2 v]
  have h2 := congrArg Finset.card h1
  simp [List.toFinset_card_of_nodup h.1] at h2
  exact h2

theorem hamPath_reverse (h : HamPath G l) : HamPath G l.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_, fun v => by simpa using h.2.2 v⟩
  rw [List.isChain_reverse]
  exact h.2.1.imp (fun a b hab => hab.symm)

/-- Extending a nodup adjacent list by a new adjacent vertex. -/
theorem chain_append_singleton {l : List V} {v : V}
    (hchain : l.IsChain G.Adj) (hlast : ∀ u ∈ l.getLast?, G.Adj u v) :
    (l ++ [v]).IsChain G.Adj := by
  apply List.IsChain.append hchain (by simp)
  intro u hu w hw
  simp at hw
  subst hw
  exact hlast u hu

/-- No two consecutive entries of a list both satisfy `p` implies
at most half (rounded up) of the entries satisfy `p`.  Applied to
a Hamiltonian path and an independent set, this is the standard
necessary condition `|S| ≤ (T + 1) / 2`. -/
theorem filter_length_le {α : Type*} {p : α → Prop} [DecidablePred p] :
    ∀ l : List α, l.IsChain (fun a b => ¬ (p a ∧ p b)) →
      2 * (l.filter p).length ≤ l.length + 1
  | [], _ => by simp
  | [a], _ => by
      by_cases ha : p a <;> simp [ha]
  | a :: b :: rest, h => by
      have hchain := List.isChain_cons_cons.mp h
      have hnot := hchain.1
      have ih := filter_length_le rest hchain.2.tail
      have hcount : (List.filter p (a :: b :: rest)).length ≤
          1 + (List.filter p rest).length := by
        by_cases ha : p a <;> by_cases hb : p b <;>
          simp [ha, hb] at hnot ⊢
      simp only [List.length_cons]
      omega

/-- Independent-set necessary condition for a Hamiltonian path. -/
theorem independent_le_of_hamPath [Fintype V] [DecidableEq V] (h : HamPath G l) {S : Finset V}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    2 * S.card ≤ Fintype.card V + 1 := by
  have hchain : l.IsChain (fun a b => ¬ (a ∈ S ∧ b ∈ S)) := by
    apply h.2.1.imp
    intro a b hab hmem
    exact hS a hmem.1 b hmem.2 hab
  have h1 := filter_length_le (p := fun a => a ∈ S) l hchain
  have h2 : (l.filter (fun a => a ∈ S)).length = S.card := by
    have : (l.filter (fun a => a ∈ S)).toFinset = S := by
      ext v
      simp [h.2.2 v]
    have hcard := congrArg Finset.card this
    rwa [List.toFinset_card_of_nodup (h.1.filter _)] at hcard
  rw [h2, hamPath_length h] at h1
  exact h1

/-- Dual-graph edge bound: maximum degree at most `4` (four faces
per tetrahedron) gives at most `2T` dual edges. -/
theorem edge_card_le_of_degree_le_four [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  have hsum : ∑ v : V, G.degree v ≤ 4 * Fintype.card V := by
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, 4 :=
          Finset.sum_le_sum fun v _ => hdeg v
      _ = 4 * Fintype.card V := by simp [Finset.sum_const, mul_comm]
  have hdeg2 := G.sum_degrees_eq_twice_card_edges
  omega

/-- Face-count arithmetic: `T` tetrahedra, `I` interior triangular
faces, `B` boundary triangles, `m` hull vertices.  From
`4T = 2I + B` and `B = 2m - 4`, the dual graph has
`I = 2T - m + 2` edges. -/
theorem interior_faces {T I B m : ℤ} (h1 : 4 * T = 2 * I + B)
    (h2 : B = 2 * m - 4) : I = 2 * T - m + 2 := by omega

/-- Cyclomatic number of the dual graph: `I - T + 1 = T - m + 3`.
In particular a tree dual graph forces `T = m - 3`. -/
theorem cyclomatic {T I B m : ℤ} (h1 : 4 * T = 2 * I + B)
    (h2 : B = 2 * m - 4) : I - T + 1 = T - m + 3 := by omega

theorem tree_dual_tet_count {T I B m : ℤ} (h1 : 4 * T = 2 * I + B)
    (h2 : B = 2 * m - 4) (htree : I = T - 1) : T = m - 3 := by omega

/-- A single tetrahedron trivially has a Hamiltonian path. -/
theorem hamPath_singleton (v : V) (hV : ∀ w : V, w = v) :
    HamPath G [v] := by
  refine ⟨by simp, by simp, fun w => by simp [hV w]⟩

/-- Two adjacent tetrahedra have a Hamiltonian path. -/
theorem hamPath_pair {a b : V} (hab : G.Adj a b)
    (hV : ∀ w : V, w = a ∨ w = b) : HamPath G [a, b] := by
  have hne : a ≠ b := G.ne_of_adj hab
  refine ⟨by simp [hne], ?_, fun w => by
    rcases hV w with rfl | rfl <;> simp⟩
  simp [List.isChain_cons_cons, hab]

theorem main_subcase [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (∀ (l : List V), HamPath G l → l.length = Fintype.card V) ∧
    (∀ (l : List V), HamPath G l → HamPath G l.reverse) ∧
    (∀ (S : Finset V), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      (∃ l, HamPath G l) → 2 * S.card ≤ Fintype.card V + 1) ∧
    ((∀ v : V, G.degree v ≤ 4) →
      G.edgeFinset.card ≤ 2 * Fintype.card V) :=
  ⟨fun _ h => hamPath_length h, fun _ h => hamPath_reverse h,
   fun _S hS ⟨_l, hl⟩ => independent_le_of_hamPath hl hS,
   edge_card_le_of_degree_le_four⟩

#print axioms hamPath_length
#print axioms hamPath_reverse
#print axioms chain_append_singleton
#print axioms filter_length_le
#print axioms independent_le_of_hamPath
#print axioms edge_card_le_of_degree_le_four
#print axioms interior_faces
#print axioms cyclomatic
#print axioms tree_dual_tet_count
#print axioms hamPath_singleton
#print axioms hamPath_pair
#print axioms main_subcase

end HamTetraSubcases
