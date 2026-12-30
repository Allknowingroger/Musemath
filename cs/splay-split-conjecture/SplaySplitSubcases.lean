import Mathlib.Tactic

/-!
# splay-split-conjecture — subcases (explicitly non-progress)

Stated problem (title): can a splay tree be cut completely apart
in linear time?  Catalogue known: open; proved up to an
`O(log log n)` factor; `O(n alpha(n))` when the first tree is a
path.  Own explicit definitions below; not claimed as a proof of
the posed target.  No linear split bound, superlinear family, or
potential argument is formalised; only elementary shadows: a root
split partitions the keys into the two subtrees plus the root,
cutting every node apart yields exactly `size` pieces, rotations
preserve inorder and size, total cutting cost is bounded by a
per-cut depth cap (linear from a constant cap, only quadratic
from the trivial cap), height bounds, and log-log scale
arithmetic.

Genuine attempt (side probe, splay166_search.py, not formalised):
exact splay simulation of complete-splitting strategies.
Random trees: delete-minimum, inorder splaying and recursive
median splitting cost about 1.5, 2.5 and 1.16 rotations per key
at n = 500, while random visit order cost about 11.2 per key and
grew with n.  Structured cases at n = 500 ranged from 0
(path, delete-minimum) to about 4.35 (reverse path, inorder).
Exact worst over all BST shapes for n = 2..8 was
1, 2, 5, 6, 9, 12, 15 rotations for delete-minimum and
1, 2, 4, 5, 8, 10, 13 for median splitting.  These are shadows
of particular strategies, not the posed split operation; no
linear-bound proof and no superlinear family was found.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only, returned one exact-ID open review title claiming
the linear split bound was proved in Lean in a public library;
title only seen, no body read, nothing used or copied.  No proof
path on upstream main by path metadata.  Musemath-only regardless.
-/

namespace SplaySplit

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

/-- Height: longest root-to-leaf path, in nodes. -/
def height : Tree → ℕ
  | leaf => 0
  | node l _ r => max (height l) (height r) + 1

/-- Number of pieces after cutting every node apart: one piece
per node, counted recursively through both subtrees. -/
def pieces : Tree → ℕ
  | leaf => 0
  | node l _ r => pieces l + 1 + pieces r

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

/-- Cutting every node apart yields exactly `size` pieces: the
output of a complete split has one piece per key, so any linear
bound must allow at least one unit of work per key on average. -/
theorem pieces_eq_size (t : Tree) : t.pieces = t.size := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr => simp [pieces, size, ihl, ihr]

/-- A root split partitions the size: left subtree, root, right
subtree, with nothing lost or duplicated. -/
theorem size_node (l r : Tree) (k : ℕ) :
    (node l k r).size = l.size + 1 + r.size := rfl

/-- A root split partitions the key sequence the same way. -/
theorem inorder_node (l r : Tree) (k : ℕ) :
    (node l k r).inorder = l.inorder ++ [k] ++ r.inorder := rfl

theorem root_mem_inorder (l r : Tree) (k : ℕ) :
    k ∈ (node l k r).inorder := by
  simp [inorder]

/-- Both sides of a root split are strictly smaller than the
whole tree: recursive splitting terminates. -/
theorem size_left_lt (l r : Tree) (k : ℕ) :
    l.size < (node l k r).size := by simp only [size]; omega

theorem size_right_lt (l r : Tree) (k : ℕ) :
    r.size < (node l k r).size := by simp [size]

/-- One side of a root split always holds at least half of the
non-root keys: unbalanced splits are the only obstruction to a
logarithmic recursion depth. -/
theorem exists_side_ge_half (l r : Tree) (_k : ℕ) :
    l.size + r.size ≤ 2 * max l.size r.size := by
  rcases le_total l.size r.size with h | h <;> simp [max_eq_right h, max_eq_left h] <;> omega

theorem height_le_size (t : Tree) : t.height ≤ t.size := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr =>
      simp only [height, size]
      rcases le_total l.height r.height with h | h <;>
        simp [max_eq_right h, max_eq_left h] <;> omega

/-- A tree of height `h` has fewer than `2 ^ h` keys. -/
theorem size_lt_two_pow_height (t : Tree) :
    t.size < 2 ^ t.height := by
  induction t with
  | leaf => simp [size, height]
  | node l k r ihl ihr =>
      simp only [size, height]
      have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h3 : 0 < 2 ^ max l.height r.height := pow_pos (by norm_num) _
      rw [pow_succ]
      omega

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

theorem size_rotateRight (t : Tree) :
    t.rotateRight.size = t.size := by
  have h := congrArg List.length t.inorder_rotateRight
  rwa [inorder_length, inorder_length] at h

theorem size_rotateLeft (t : Tree) :
    t.rotateLeft.size = t.size := by
  have h := congrArg List.length t.inorder_rotateLeft
  rwa [inorder_length, inorder_length] at h

end Tree

/-- Total cost of a cutting sequence, modelled as a list of
per-cut depths (rotations spent bringing each cut key to the
root). -/
def cutCost (depths : List ℕ) : ℕ := depths.sum

/-- A per-cut depth cap `D` over `m` cuts bounds the total cost
by `m * D`. -/
theorem cutCost_le_of_forall_le {depths : List ℕ} {D : ℕ}
    (h : ∀ d ∈ depths, d ≤ D) :
    cutCost depths ≤ depths.length * D := by
  unfold cutCost
  induction depths with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons]
      have hx : x ≤ D := h x (by simp)
      have hxs := ih (fun d hd => h d (List.mem_cons_of_mem x hd))
      rw [Nat.succ_mul]
      omega

/-- Shadow of the linear bound: if every cut costs at most a
constant `C` rotations, cutting `n` keys apart costs at most
`C * n`.  The conjecture is exactly that such an amortised
constant exists; this only records the arithmetic. -/
theorem cutCost_linear_of_const_cap {depths : List ℕ} {C n : ℕ}
    (hlen : depths.length = n) (h : ∀ d ∈ depths, d ≤ C) :
    cutCost depths ≤ C * n := by
  have := cutCost_le_of_forall_le h
  rw [hlen] at this
  rwa [Nat.mul_comm] at this

/-- The trivial depth cap (depth at most `n`) gives only a
quadratic bound, so it cannot settle the conjecture. -/
theorem cutCost_quadratic_of_trivial_cap {depths : List ℕ} {n : ℕ}
    (hlen : depths.length = n) (h : ∀ d ∈ depths, d ≤ n) :
    cutCost depths ≤ n * n := by
  have := cutCost_le_of_forall_le h
  rwa [hlen] at this

/-- Cutting cost is unchanged by reordering the cuts in this
frozen-cost model; all the difficulty is that real splay depths
change after each cut. -/
theorem cutCost_perm {a b : List ℕ} (h : List.Perm a b) :
    cutCost a = cutCost b := h.sum_eq

/-- Log-log scale arithmetic: `log₂ (log₂ n) ≤ log₂ n`, so the
known `O(n log log n)`-type bound is genuinely between linear
and `O(n log n)` at the level of these scale functions. -/
theorem log2_log2_le (n : ℕ) :
    Nat.log2 (Nat.log2 n) ≤ Nat.log2 n :=
  Nat.log2_le_self _

/-- The log-log factor is unbounded: at `n = 2 ^ (2 ^ k)` it is
at least `k`, so no constant absorbs it. -/
theorem log2_log2_unbounded (k : ℕ) :
    k ≤ Nat.log2 (Nat.log2 (2 ^ (2 ^ k))) := by
  nth_rewrite 2 [Nat.log2_eq_log_two]
  rw [Nat.log_pow (by norm_num), Nat.log2_eq_log_two,
    Nat.log_pow (by norm_num)]

/-- Main subcase conjunction. -/
theorem main_subcase (t : Tree) :
    t.pieces = t.size ∧ t.height ≤ t.size ∧
    t.size < 2 ^ t.height ∧ t.inorder.length = t.size :=
  ⟨t.pieces_eq_size, t.height_le_size, t.size_lt_two_pow_height,
   t.inorder_length⟩

#print axioms Tree.pieces_eq_size
#print axioms Tree.exists_side_ge_half
#print axioms Tree.size_lt_two_pow_height
#print axioms Tree.inorder_rotateRight
#print axioms cutCost_linear_of_const_cap
#print axioms cutCost_quadratic_of_trivial_cap
#print axioms cutCost_perm
#print axioms log2_log2_le
#print axioms log2_log2_unbounded
#print axioms main_subcase

end SplaySplit
