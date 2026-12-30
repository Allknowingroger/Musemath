import Mathlib.Tactic

/-!
# splay-sequential-constant — subcases (explicitly non-progress)

Stated problem (title): how many rotations does a splay tree need to
visit all keys in order?  Catalogue known: between `4n` and `5.5n`
rotations.  Own explicit definitions below; not claimed as a proof
of the posed target.  No sequential-access upper bound, lower-bound
family, or exact constant is formalised; only elementary shadows:
rotations preserve inorder sequence and tree size, bringing a node
at depth `d` to the root takes exactly `d` single rotations in the
depth model, total cost is bounded by per-access depth bounds, the
sequential key list has `n` distinct keys, a static chain has
quadratic total depth, and the arithmetic of the known constants.

Genuine attempt (side probe, splay124_search.py, not formalised):
exact splay simulation gave sequential-access ratios `0.999`/`4.374`
at `n = 1000` for right/left chains (forward), `2.401` balanced,
mean `2.530` random BST; at `n = 10000` left chain `4.411`,
balanced `2.335`, random mean `2.554`.  Repeated forward passes on
the right chain cost `999, 4374, 4374` at `n = 1000`.  Exact maxima
over insertion permutations for `n = 2..8` were
`2, 4, 8, 10, 14, 18, 22` rotations.  No improved constant and no
lower-bound proof was found.
-/

namespace Splay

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
  | node l k r ihl ihr =>
      simp [inorder, size, ihl, ihr]; omega

theorem size_pos_of_node (l r : Tree) (k : ℕ) : 0 < (node l k r).size := by
  simp [size]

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

/-- Rotations preserve the multiset of keys, via inorder. -/
theorem inorder_rotateRight_rotateLeft (t : Tree) :
    t.rotateRight.rotateLeft.inorder = t.inorder := by
  rw [inorder_rotateLeft, inorder_rotateRight]

end Tree

/-- Single rotations needed to bring a node at depth `d` to the root:
each rotation reduces its depth by exactly one. -/
def rotationsToRoot : ℕ → ℕ
  | 0 => 0
  | d + 1 => rotationsToRoot d + 1

theorem rotationsToRoot_eq (d : ℕ) : rotationsToRoot d = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rotationsToRoot, ih]

/-- Total rotation cost of a list of access depths. -/
def totalCost (ds : List ℕ) : ℕ := ds.sum

theorem totalCost_le_of_forall_le {ds : List ℕ} {D : ℕ}
    (h : ∀ d ∈ ds, d ≤ D) : totalCost ds ≤ ds.length * D := by
  induction ds with
  | nil => simp [totalCost]
  | cons d ds ih =>
      have hd : d ≤ D := h d (by simp)
      have hds : totalCost ds ≤ ds.length * D :=
        ih (fun x hx => h x (by simp [hx]))
      simp only [totalCost, List.sum_cons, List.length_cons] at *
      calc d + ds.sum ≤ D + ds.length * D := Nat.add_le_add hd hds
        _ = (ds.length + 1) * D := by ring

theorem le_totalCost_of_forall_ge {ds : List ℕ} {c : ℕ}
    (h : ∀ d ∈ ds, c ≤ d) : ds.length * c ≤ totalCost ds := by
  induction ds with
  | nil => simp [totalCost]
  | cons d ds ih =>
      have hd : c ≤ d := h d (by simp)
      have hds : ds.length * c ≤ totalCost ds :=
        ih (fun x hx => h x (by simp [hx]))
      simp only [totalCost, List.sum_cons, List.length_cons] at *
      calc (ds.length + 1) * c = c + ds.length * c := by ring
        _ ≤ d + ds.sum := Nat.add_le_add hd hds

/-- Sequential access visits each of the `n` keys exactly once. -/
theorem sequential_length (n : ℕ) : (List.range n).length = n :=
  List.length_range

theorem sequential_nodup (n : ℕ) : (List.range n).Nodup :=
  List.nodup_range

/-- If every sequential access has depth at most `D`, the total
rotation count is at most `n * D`. -/
theorem sequential_total_le {n D : ℕ} {ds : List ℕ}
    (hlen : ds.length = n) (h : ∀ d ∈ ds, d ≤ D) :
    totalCost ds ≤ n * D := by
  rw [← hlen]; exact totalCost_le_of_forall_le h

/-- Static chain depths `0, 1, …, n-1` sum quadratically: twice the
total is `n * (n - 1)`, so restructuring is essential. -/
theorem chain_depth_sum (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ]
      cases n with
      | zero => rfl
      | succ m =>
          simp only [Nat.add_sub_cancel] at *
          nlinarith [ih]

/-- Arithmetic of the catalogue constants: `4n ≤ 5.5n`, gap `1.5n`
(doubled to stay integral). -/
theorem constants_gap (n : ℕ) : 2 * (4 * n) + 3 * n = 11 * n := by ring

theorem constants_le (n : ℕ) : 8 * n ≤ 11 * n := by omega

/-- A constant-factor bound `c * n` with `c ≥ 4` is not implied by
the per-access bound alone when depths can reach `n - 1`: the chain
depth list violates any fixed per-access cap for large `n`. -/
theorem chain_depth_unbounded (D : ℕ) :
    ∃ d ∈ List.range (D + 2), D < d :=
  ⟨D + 1, by simp, by omega⟩

theorem main_subcase (t : Tree) (n : ℕ) :
    t.rotateRight.inorder = t.inorder ∧
    t.rotateLeft.size = t.size ∧
    rotationsToRoot n = n ∧
    (List.range n).length = n ∧
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) ∧
    8 * n ≤ 11 * n :=
  ⟨Tree.inorder_rotateRight t, Tree.size_rotateLeft t,
   rotationsToRoot_eq n, sequential_length n, chain_depth_sum n,
   constants_le n⟩

#print axioms Tree.inorder_rotateRight
#print axioms Tree.inorder_rotateLeft
#print axioms Tree.size_rotateRight
#print axioms rotationsToRoot_eq
#print axioms totalCost_le_of_forall_le
#print axioms le_totalCost_of_forall_ge
#print axioms sequential_nodup
#print axioms chain_depth_sum
#print axioms main_subcase

end Splay
