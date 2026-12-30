import Mathlib.Tactic

/-!
# Almost-quadratic unweighted tree edit distance — subcases

Stated problem: is there an almost-quadratic-time algorithm for
unweighted (ordered, labelled) tree edit distance?  This file uses
its own explicit definitions and is **not** claimed as a proof of the
posed target: no algorithm and no lower bound is given.

What is proved is the elementary landscape of the preorder-encoding
edit distance: ordered labelled trees, their preorder label sequences
(size is the sequence length, label counts are sequence counts), and
the unit-cost insert/delete/relabel edit distance `ed` between label
sequences — the path-tree case of tree edit distance.  For `ed`:
distance to the empty sequence, `ed xs xs = 0`, the trivial upper
bound `ed xs ys ≤ |xs| + |ys|`, the length-difference and
label-count-difference lower bounds, monotonicity under a common head
label and under appending a common suffix, and that one relabel,
insertion or deletion changes the distance by at most the obvious
amount.  For trees: relabelling only the root of a tree changes its
preorder sequence in one position, so the encoding distance is at
most one, and trees of different sizes are at encoding distance at
least the size difference.

Genuine attempt (side probes, not formalised, ted107_search.py):
exact Tai-mapping enumeration on random ordered labelled trees
(3 labels) explored a mean of 30.8 / 203.5 / 1336.1 / 7524.2 complete
mappings at `n = 4 / 6 / 8 / 10` nodes (maxima 50 / 416 / 2422 /
11719), with mean distances 3.23 / 5.20 / 7.30 / 8.64 — the mapping
space grows far faster than quadratic.  The number of distinct
leftmost-leaf descendants (the keyroot count driving Zhang–Shasha
style dynamic programming) averaged 4.4 / 8.7 / 16.6 / 33.2 at
`n = 10 / 20 / 40 / 80` for random trees, was 1 for a 50-node path
and 49 for a 50-node star, so keyroot-pair tables are quadratic in
the worst case before any per-cell work.  Path trees reproduced
string edit distance exactly in the tested cases, and a 7-node star
was at distance 10 from a 7-node path with the same labels.  No
almost-quadratic algorithm and no lower bound was found.

Disclosure: the all-of-GitHub exact search returned 0 exact pull
requests, issues, titles and repositories, and code search returned
8 hits by path only (data/catalogue/atlas mirrors), with no
`proofs/` path: non-duplicate, not crowded by exact search.  No
bodies were read and nothing was used or copied.
-/

namespace TreeEdit

variable {α : Type*} [DecidableEq α]

/-- Unit-cost insert/delete/relabel edit distance between label
sequences (the path-tree case). -/
def ed : List α → List α → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys =>
      min (ed xs ys + (if x = y then 0 else 1))
        (min (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1))
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem ed_nil_left (ys : List α) : ed [] ys = ys.length := by
  cases ys <;> simp [ed]

theorem ed_nil_right (xs : List α) : ed xs [] = xs.length := by
  cases xs <;> simp [ed]

theorem ed_cons_cons (x y : α) (xs ys : List α) :
    ed (x :: xs) (y :: ys) =
      min (ed xs ys + (if x = y then 0 else 1))
        (min (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1)) := by
  rw [ed]

omit [DecidableEq α] in
/-- Strong induction principle on total length, for `ed` lemmas. -/
theorem ed_ind {P : List α → List α → Prop}
    (h : ∀ xs ys, (∀ xs' ys', xs'.length + ys'.length < xs.length + ys.length →
      P xs' ys') → P xs ys) : ∀ xs ys, P xs ys := by
  intro xs ys
  induction' hn : xs.length + ys.length using Nat.strong_induction_on with n ih
    generalizing xs ys
  exact h xs ys (fun xs' ys' hlt => ih _ (by omega) xs' ys' rfl)

theorem ed_self (xs : List α) : ed xs xs = 0 := by
  induction xs with
  | nil => simp [ed_nil_left]
  | cons x xs ih =>
      rw [ed_cons_cons]
      simp [ih]

theorem ed_le_length_add (xs ys : List α) :
    ed xs ys ≤ xs.length + ys.length := by
  induction xs, ys using ed_ind with
  | h xs ys ih =>
      match xs, ys with
      | [], ys => simp [ed_nil_left]
      | x :: xs, [] => simp [ed_nil_right]
      | x :: xs, y :: ys =>
          rw [ed_cons_cons]
          have h1 := ih xs ys (by simp only [List.length_cons]; omega)
          simp only [List.length_cons]
          split <;> omega

/-- The target length exceeds the source length by at most the
distance: insertions are the only way to grow. -/
theorem length_le_ed_add (xs ys : List α) :
    ys.length ≤ ed xs ys + xs.length := by
  induction xs, ys using ed_ind with
  | h xs ys ih =>
      match xs, ys with
      | [], ys => simp [ed_nil_left]
      | x :: xs, [] => simp
      | x :: xs, y :: ys =>
          rw [ed_cons_cons]
          have h1 := ih xs ys (by simp only [List.length_cons]; omega)
          have h2 := ih xs (y :: ys) (by simp only [List.length_cons]; omega)
          have h3 := ih (x :: xs) ys (by simp only [List.length_cons]; omega)
          simp only [List.length_cons] at *
          omega

/-- Companion bound: the source length exceeds the target length by
at most the distance. -/
theorem length_le_ed_add' (xs ys : List α) :
    xs.length ≤ ed xs ys + ys.length := by
  induction xs, ys using ed_ind with
  | h xs ys ih =>
      match xs, ys with
      | [], ys => simp
      | x :: xs, [] => simp [ed_nil_right]
      | x :: xs, y :: ys =>
          rw [ed_cons_cons]
          have h1 := ih xs ys (by simp only [List.length_cons]; omega)
          have h2 := ih xs (y :: ys) (by simp only [List.length_cons]; omega)
          have h3 := ih (x :: xs) ys (by simp only [List.length_cons]; omega)
          simp only [List.length_cons] at *
          omega

/-- Length-difference lower bound. -/
theorem length_sub_le_ed (xs ys : List α) :
    ys.length - xs.length ≤ ed xs ys ∧ xs.length - ys.length ≤ ed xs ys := by
  constructor
  · have h := length_le_ed_add xs ys; omega
  · have h := length_le_ed_add' xs ys; omega

/-- Label-count lower bound: each operation changes the count of a
fixed label by at most one. -/
theorem count_le_ed_add (a : α) (xs ys : List α) :
    ys.count a ≤ ed xs ys + xs.count a := by
  induction xs, ys using ed_ind with
  | h xs ys ih =>
      match xs, ys with
      | [], ys =>
          rw [ed_nil_left]
          simp [List.count_le_length]
      | x :: xs, [] => simp
      | x :: xs, y :: ys =>
          rw [ed_cons_cons]
          have h1 := ih xs ys (by simp only [List.length_cons]; omega)
          have h2 := ih xs (y :: ys) (by simp only [List.length_cons]; omega)
          have h3 := ih (x :: xs) ys (by simp only [List.length_cons]; omega)
          have hbound : ∀ b : α,
              (if (b == a) = true then (1 : ℕ) else 0) ≤ 1 :=
            fun b => by split <;> omega
          have hbx := hbound x
          have hby := hbound y
          simp only [min_def]
          split_ifs <;> by_cases hxy : x = y <;>
            simp only [hxy, List.count_cons] at * <;>
            split_ifs <;> (try simp_all) <;> omega
theorem count_sub_le_ed (a : α) (xs ys : List α) :
    ys.count a - xs.count a ≤ ed xs ys := by
  have h := count_le_ed_add a xs ys; omega

/-- A common head label can be matched for free. -/
theorem ed_cons_self_le (x : α) (xs ys : List α) :
    ed (x :: xs) (x :: ys) ≤ ed xs ys := by
  rw [ed_cons_cons]
  simp

/-- One relabel at the head costs at most one more. -/
theorem ed_cons_le_succ (x y : α) (xs ys : List α) :
    ed (x :: xs) (y :: ys) ≤ ed xs ys + 1 := by
  rw [ed_cons_cons]
  split <;> omega

/-- Deleting the head costs at most one more. -/
theorem ed_cons_left_le (x : α) (xs ys : List α) :
    ed (x :: xs) ys ≤ ed xs ys + 1 := by
  match ys with
  | [] => simp [ed_nil_right]
  | y :: ys =>
      rw [ed_cons_cons]
      omega

/-- Inserting a head costs at most one more. -/
theorem ed_cons_right_le (y : α) (xs ys : List α) :
    ed xs (y :: ys) ≤ ed xs ys + 1 := by
  match xs with
  | [] => simp [ed_nil_left]
  | x :: xs =>
      rw [ed_cons_cons]
      omega

/-- Inserting a whole block before a common suffix. -/
theorem ed_insert_block_le (ys zs : List α) :
    ed zs (ys ++ zs) ≤ ys.length := by
  induction ys with
  | nil => simp [ed_self]
  | cons y ys ih =>
      have h1 : ed zs (y :: (ys ++ zs)) ≤ ed zs (ys ++ zs) + 1 :=
        ed_cons_right_le y zs (ys ++ zs)
      simp only [List.cons_append, List.length_cons]
      omega

/-- Deleting a whole block before a common suffix. -/
theorem ed_delete_block_le (xs zs : List α) :
    ed (xs ++ zs) zs ≤ xs.length := by
  induction xs with
  | nil => simp [ed_self]
  | cons x xs ih =>
      have h1 : ed (x :: (xs ++ zs)) zs ≤ ed (xs ++ zs) zs + 1 :=
        ed_cons_left_le x (xs ++ zs) zs
      simp only [List.cons_append, List.length_cons]
      omega

/-- Appending a common suffix does not increase the distance. -/
theorem ed_append_suffix_le (xs ys zs : List α) :
    ed (xs ++ zs) (ys ++ zs) ≤ ed xs ys := by
  induction xs, ys using ed_ind with
  | h xs ys ih =>
      match xs, ys with
      | [], ys =>
          simp only [List.nil_append]
          rw [ed_nil_left]
          exact ed_insert_block_le ys zs
      | x :: xs, [] =>
          simp only [List.nil_append]
          rw [ed_nil_right]
          exact ed_delete_block_le (x :: xs) zs
      | x :: xs, y :: ys =>
          simp only [List.cons_append]
          rw [ed_cons_cons, ed_cons_cons]
          have h1 := ih xs ys (by simp only [List.length_cons]; omega)
          have h2 := ih xs (y :: ys) (by simp only [List.length_cons]; omega)
          have h3 := ih (x :: xs) ys (by simp only [List.length_cons]; omega)
          simp only [List.cons_append] at h2 h3
          have hm1 := min_le_left (ed xs ys + (if x = y then 0 else 1))
            (min (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1))
          have hm2 := min_le_right (ed xs ys + (if x = y then 0 else 1))
            (min (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1))
          have hm3 := min_le_left (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1)
          have hm4 := min_le_right (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1)
          have hn1 := min_le_left (ed (xs ++ zs) (ys ++ zs) + (if x = y then 0 else 1))
            (min (ed (xs ++ zs) (y :: (ys ++ zs)) + 1)
              (ed (x :: (xs ++ zs)) (ys ++ zs) + 1))
          have hn2 := min_le_right (ed (xs ++ zs) (ys ++ zs) + (if x = y then 0 else 1))
            (min (ed (xs ++ zs) (y :: (ys ++ zs)) + 1)
              (ed (x :: (xs ++ zs)) (ys ++ zs) + 1))
          have hn3 := min_le_left (ed (xs ++ zs) (y :: (ys ++ zs)) + 1)
            (ed (x :: (xs ++ zs)) (ys ++ zs) + 1)
          have hn4 := min_le_right (ed (xs ++ zs) (y :: (ys ++ zs)) + 1)
            (ed (x :: (xs ++ zs)) (ys ++ zs) + 1)
          split <;> omega

/-- Ordered labelled trees. -/
inductive Tree (α : Type*) where
  | node : α → List (Tree α) → Tree α

namespace Tree

/-- Number of nodes. -/
def size : Tree α → ℕ
  | node _ ts => 1 + (ts.map size).sum
termination_by t => sizeOf t
decreasing_by
  rename_i ts x hmem
  have h := List.sizeOf_lt_of_mem hmem
  simp only [Tree.node.sizeOf_spec]
  omega

/-- Preorder label sequence. -/
def preorder : Tree α → List α
  | node a ts => a :: (ts.map preorder).flatten
termination_by t => sizeOf t
decreasing_by
  rename_i x hmem
  have h := List.sizeOf_lt_of_mem hmem
  simp only [Tree.node.sizeOf_spec]
  omega

omit [DecidableEq α] in theorem size_node (a : α) (ts : List (Tree α)) :
    size (node a ts) = 1 + (ts.map size).sum := by
  rw [size]

omit [DecidableEq α] in theorem preorder_node (a : α) (ts : List (Tree α)) :
    preorder (node a ts) = a :: (ts.map preorder).flatten := by
  rw [preorder]

end Tree

omit [DecidableEq α] in theorem sizeOf_child_lt {a : α} {ts : List (Tree α)} {s : Tree α}
    (hs : s ∈ ts) : sizeOf s < sizeOf (Tree.node a ts) := by
  have h := List.sizeOf_lt_of_mem hs
  simp only [Tree.node.sizeOf_spec]
  omega

omit [DecidableEq α] in
/-- Preorder length is the tree size. -/
theorem length_preorder (t : Tree α) :
    (Tree.preorder t).length = Tree.size t := by
  induction' hn : sizeOf t using Nat.strong_induction_on with n ih
    generalizing t
  cases t with
  | node a ts =>
      have key : ∀ ts : List (Tree α), (∀ s ∈ ts, sizeOf s < n) →
          (ts.map (fun s => (Tree.preorder s).length)).sum =
            (ts.map Tree.size).sum := by
        intro ts
        induction ts with
        | nil => intro _; simp
        | cons s ts ihts =>
            intro hlt
            simp only [List.map_cons, List.sum_cons]
            rw [ih _ (hlt s (by simp)) s rfl,
              ihts (fun u hu => hlt u (by simp [hu]))]
      rw [Tree.preorder_node, Tree.size_node]
      simp only [List.length_cons, List.length_flatten, List.map_map,
        Function.comp_def]
      rw [key ts (fun s hs => by
        have h := sizeOf_child_lt (a := a) hs; omega)]
      omega

/-- Relabelling only the root: encoding distance at most one. -/
theorem ed_preorder_root_relabel (a b : α) (ts : List (Tree α)) :
    ed (Tree.preorder (Tree.node a ts)) (Tree.preorder (Tree.node b ts)) ≤ 1 := by
  rw [Tree.preorder_node, Tree.preorder_node]
  have h := ed_cons_le_succ a b (ts.map Tree.preorder).flatten
    (ts.map Tree.preorder).flatten
  rwa [ed_self] at h

/-- Same root label and same children: encoding distance zero. -/
theorem ed_preorder_self (t : Tree α) :
    ed (Tree.preorder t) (Tree.preorder t) = 0 := ed_self _

/-- Encoding distance is at most the sum of the sizes. -/
theorem ed_preorder_le (s t : Tree α) :
    ed (Tree.preorder s) (Tree.preorder t) ≤ Tree.size s + Tree.size t := by
  have h := ed_le_length_add (Tree.preorder s) (Tree.preorder t)
  rwa [length_preorder, length_preorder] at h

/-- Encoding distance is at least the size difference. -/
theorem size_sub_le_ed_preorder (s t : Tree α) :
    Tree.size t - Tree.size s ≤ ed (Tree.preorder s) (Tree.preorder t) := by
  have h := (length_sub_le_ed (Tree.preorder s) (Tree.preorder t)).1
  rwa [length_preorder, length_preorder] at h

theorem main_subcase (a b : α) (ts : List (Tree α)) (s t : Tree α) :
    ed (Tree.preorder (Tree.node a ts)) (Tree.preorder (Tree.node b ts)) ≤ 1 ∧
      Tree.size t - Tree.size s ≤ ed (Tree.preorder s) (Tree.preorder t) ∧
      ed (Tree.preorder s) (Tree.preorder t) ≤ Tree.size s + Tree.size t :=
  ⟨ed_preorder_root_relabel a b ts, size_sub_le_ed_preorder s t,
    ed_preorder_le s t⟩

#print axioms ed_nil_left
#print axioms ed_self
#print axioms ed_le_length_add
#print axioms length_sub_le_ed
#print axioms count_sub_le_ed
#print axioms ed_cons_self_le
#print axioms ed_append_suffix_le
#print axioms length_preorder
#print axioms ed_preorder_root_relabel
#print axioms size_sub_le_ed_preorder
#print axioms main_subcase

end TreeEdit
