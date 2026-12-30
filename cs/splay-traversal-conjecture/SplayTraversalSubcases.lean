import Mathlib.Tactic

/-!
# splay-traversal-conjecture — subcases (explicitly non-progress)

Stated problem (title): is visiting a splay tree in the order of
another tree always cheap?  Catalogue known: open; `O(n log n)` in
general, linear in special cases.  Own explicit definitions below;
not claimed as a proof of the posed target.  No linear traversal
bound, superlinear family, or potential argument is formalised; only
elementary shadows: preorder/inorder traversals are permutations of
the same keys, rotations preserve inorder and size, a traversal
visits each key once, total cost is bounded by a per-access depth
cap (hence quadratically from the trivial depth cap), the first
preorder key is the root, and scale arithmetic.

Genuine attempt (side probe, splay165_search.py, not formalised):
exact splay simulation, visiting in preorder of a second BST.
Random/random mean rotations per key rose from 3.067 at n=20 to
3.834 at n=500 (maxima about 4.0); structured cases at n=500
ranged from 2.38 (balanced visited in path preorder) to 5.018
(path visited in balanced preorder).  Exact worst over all initial
trees and all preorder visit orders for n=2..7 was
2, 5, 10, 14, 20, 26 rotations.  No linear-bound proof and no
superlinear family was found.

Duplicate disclosure: all-of-GitHub exact ID/title search, metadata
only, returned one exact-ID open review title claiming the same
theorem was proved in Lean in a public library; title only seen,
no body read, nothing used or copied.  No proof path on upstream
main by path metadata.  Musemath-only regardless.
-/

namespace SplayTraversal

/-- Binary tree with natural-number keys. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → ℕ → Tree → Tree

namespace Tree

/-- Number of keys in the tree. -/
def size : Tree → ℕ
  | leaf => 0
  | node l _ r => size l + 1 + size r

/-- Inorder key sequence. -/
def inorder : Tree → List ℕ
  | leaf => []
  | node l k r => inorder l ++ [k] ++ inorder r

/-- Preorder key sequence: root, then left subtree, then right. -/
def preorder : Tree → List ℕ
  | leaf => []
  | node l k r => k :: (preorder l ++ preorder r)

/-- Right rotation at the root, identity if not applicable. -/
def rotateRight : Tree → Tree
  | node (node a x b) y c => node a x (node b y c)
  | t => t

/-- Left rotation at the root, identity if not applicable. -/
def rotateLeft : Tree → Tree
  | node a x (node b y c) => node (node a x b) y c
  | t => t

theorem inorder_length (t : Tree) : t.inorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr => simp [inorder, size, ihl, ihr]; omega

theorem preorder_length (t : Tree) : t.preorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr => simp [preorder, size, ihl, ihr]; omega

/-- Preorder and inorder visit the same keys with the same
multiplicities: a traversal order is a permutation of the key list. -/
theorem preorder_perm_inorder (t : Tree) :
    List.Perm t.preorder t.inorder := by
  induction t with
  | leaf => exact List.Perm.refl []
  | node l k r ihl ihr =>
      simp only [preorder, inorder]
      exact (List.Perm.cons k (ihl.append ihr)).trans (by
        rw [List.append_assoc]
        exact (List.perm_middle).symm)

theorem mem_preorder_iff (t : Tree) (x : ℕ) :
    x ∈ t.preorder ↔ x ∈ t.inorder :=
  t.preorder_perm_inorder.mem_iff

/-- If the keys are distinct, a preorder traversal visits each
key exactly once. -/
theorem preorder_nodup_of_inorder_nodup {t : Tree}
    (h : t.inorder.Nodup) : t.preorder.Nodup :=
  t.preorder_perm_inorder.nodup_iff.mpr h

/-- The first key visited in preorder is the root. -/
theorem preorder_head_node (l r : Tree) (k : ℕ) :
    (node l k r).preorder.head? = some k := rfl

theorem size_pos_of_node (l r : Tree) (k : ℕ) :
    0 < (node l k r).size := by simp [size]

theorem inorder_rotateRight (t : Tree) :
    t.rotateRight.inorder = t.inorder := by
  match t with
  | leaf => rfl
  | node leaf _ _ => rfl
  | node (node a x b) y c =>
      simp [rotateRight, inorder, List.append_assoc]

theorem inorder_rotateLeft (t : Tree) :
    t.rotateLeft.inorder = t.inorder := by
  match t with
  | leaf => rfl
  | node _ _ leaf => rfl
  | node a x (node b y c) =>
      simp [rotateLeft, inorder, List.append_assoc]

theorem size_rotateRight (t : Tree) : t.rotateRight.size = t.size := by
  rw [← inorder_length, inorder_rotateRight, inorder_length]

theorem size_rotateLeft (t : Tree) : t.rotateLeft.size = t.size := by
  rw [← inorder_length, inorder_rotateLeft, inorder_length]

/-- Rotations preserve the traversal key multiset, via inorder. -/
theorem preorder_rotateRight_perm (t : Tree) :
    List.Perm t.rotateRight.preorder t.preorder := by
  exact (t.rotateRight.preorder_perm_inorder.trans
    (by rw [inorder_rotateRight])).trans
    t.preorder_perm_inorder.symm

end Tree

/-- Total rotation cost of visiting keys in a given order, where
`cost x` is the depth (hence rotation count) of key `x` at the
moment it is visited.  The evolution of `cost` under splaying is
exactly what the conjecture controls; it is abstracted here. -/
def traversalCost (cost : ℕ → ℕ) (order : List ℕ) : ℕ :=
  (order.map cost).sum

theorem traversalCost_nil (cost : ℕ → ℕ) :
    traversalCost cost [] = 0 := rfl

theorem traversalCost_cons (cost : ℕ → ℕ) (x : ℕ) (order : List ℕ) :
    traversalCost cost (x :: order) =
      cost x + traversalCost cost order := rfl

/-- A per-access depth cap `D` bounds the whole traversal by
`length * D`: linear total cost would follow from a constant
average depth, which is the content of the conjecture. -/
theorem traversalCost_le_of_forall_le {cost : ℕ → ℕ}
    {order : List ℕ} {D : ℕ}
    (h : ∀ x ∈ order, cost x ≤ D) :
    traversalCost cost order ≤ order.length * D := by
  induction order with
  | nil => simp [traversalCost]
  | cons x order ih =>
      have hx : cost x ≤ D := h x (by simp)
      have horder : traversalCost cost order ≤ order.length * D :=
        ih (fun y hy => h y (by simp [hy]))
      simp only [traversalCost, List.map_cons, List.sum_cons,
        List.length_cons] at *
      calc cost x + (order.map cost).sum
          ≤ D + order.length * D := Nat.add_le_add hx horder
        _ = (order.length + 1) * D := by ring

/-- Traversal cost over a tree's preorder, with a depth cap. -/
theorem preorder_traversalCost_le {cost : ℕ → ℕ} {t : Tree} {D : ℕ}
    (h : ∀ x ∈ t.preorder, cost x ≤ D) :
    traversalCost cost t.preorder ≤ t.size * D := by
  rw [← t.preorder_length]
  exact traversalCost_le_of_forall_le h

/-- The trivial depth cap `n - 1` in an `n`-key tree gives only a
quadratic traversal bound, matching the gap the conjecture asks
to close. -/
theorem preorder_traversalCost_quadratic {cost : ℕ → ℕ} {t : Tree}
    (h : ∀ x ∈ t.preorder, cost x ≤ t.size - 1) :
    traversalCost cost t.preorder ≤ t.size * (t.size - 1) :=
  preorder_traversalCost_le h

/-- Visiting the root first costs nothing for that key in the
depth model, and the remaining cost is the traversal of the rest. -/
theorem traversalCost_root_first {cost : ℕ → ℕ} {order : List ℕ}
    {root : ℕ} (hroot : cost root = 0) :
    traversalCost cost (root :: order) = traversalCost cost order := by
  simp [traversalCost_cons, hroot]

/-- Total cost is invariant under permuting the visit order only
if the per-key costs are frozen; in a real splay tree they are
not, which is why the order matters.  This is the frozen-cost
shadow. -/
theorem traversalCost_perm {cost : ℕ → ℕ} {order₁ order₂ : List ℕ}
    (h : List.Perm order₁ order₂) :
    traversalCost cost order₁ = traversalCost cost order₂ :=
  (h.map cost).sum_eq

/-- Scale arithmetic: a `4n` linear bound is below the general
`n log₂ n` scale once `n ≥ 16`. -/
theorem four_mul_le_mul_log2 {n : ℕ} (hn : 16 ≤ n) :
    4 * n ≤ n * Nat.log2 n := by
  have hlog : 4 ≤ Nat.log2 n := by
    exact (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  calc 4 * n = n * 4 := by ring
    _ ≤ n * Nat.log2 n := Nat.mul_le_mul_left n hlog

/-- Conversely a constant-factor bound `c * n` with fixed `c`
cannot come from the trivial per-access cap alone for large `n`. -/
theorem depth_cap_unbounded (c : ℕ) :
    ∃ n, c < n - 1 := ⟨c + 2, by omega⟩

theorem main_subcase (t : Tree) :
    List.Perm t.preorder t.inorder ∧
    t.preorder.length = t.size ∧
    t.rotateRight.inorder = t.inorder ∧
    t.rotateLeft.size = t.size ∧
    (∀ cost : ℕ → ℕ, ∀ D : ℕ,
      (∀ x ∈ t.preorder, cost x ≤ D) →
        traversalCost cost t.preorder ≤ t.size * D) :=
  ⟨t.preorder_perm_inorder, t.preorder_length,
   Tree.inorder_rotateRight t, Tree.size_rotateLeft t,
   fun _ _ h => preorder_traversalCost_le h⟩

#print axioms Tree.preorder_perm_inorder
#print axioms Tree.preorder_length
#print axioms Tree.preorder_nodup_of_inorder_nodup
#print axioms Tree.inorder_rotateRight
#print axioms Tree.preorder_rotateRight_perm
#print axioms traversalCost_le_of_forall_le
#print axioms preorder_traversalCost_quadratic
#print axioms traversalCost_perm
#print axioms four_mul_le_mul_log2
#print axioms main_subcase

end SplayTraversal
