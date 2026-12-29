import Mathlib.Tactic

/-!
# sort-23-elements — subcases (explicitly non-progress)

Stated problem: can 23 different numbers be sorted by pairwise
comparisons with at most 75 comparisons in the worst case?
Known (from the statement): the answer is 75 or 76; merge
insertion (Ford–Johnson) needs 76 and the counting bound gives 75.
This file uses its own explicit decision-tree definitions below and
is **not** claimed as a proof of the posed target; whether a tree
of depth 75 exists is untouched.  What is formalised here is the
counting bound itself: a correct sorting decision tree for `n`
elements has at least `Nat.factorial n` leaves, hence depth at least 75 for
`n = 23`, since `2 ^ 74 < Nat.factorial 23`.

Genuine attempt (double thinking time): exact poset-state
decision-tree search for small `n`, Ford–Johnson comparison counts
and simulation at `n = 23`, and slack analysis of the counting
bound.  See the folder README for the numbers; no depth-75 tree and
no stronger lower bound was found.
-/

namespace Sort56

/-- A comparison decision tree for sorting `n` elements: a leaf is
labelled by the output ordering (a permutation), an internal node
compares elements `i` and `j` and branches on the outcome. -/
inductive Tree (n : ℕ) where
  | leaf (σ : Equiv.Perm (Fin n)) : Tree n
  | node (i j : Fin n) (l r : Tree n) : Tree n

/-- Worst-case number of comparisons. -/
def depth : Tree n → ℕ
  | .leaf _ => 0
  | .node _ _ l r => max (depth l) (depth r) + 1

/-- The list of leaf labels. -/
def leaves : Tree n → List (Equiv.Perm (Fin n))
  | .leaf σ => [σ]
  | .node _ _ l r => leaves l ++ leaves r

/-- Evaluate the tree on input values `f`: at a node comparing
`i, j`, go left if `f i < f j`, else right. -/
def eval : Tree n → (Fin n → Fin n) → Equiv.Perm (Fin n)
  | .leaf σ, _ => σ
  | .node i j l r, f => if f i < f j then eval l f else eval r f

/-- The tree sorts: for injective inputs, the output ordering puts
the values in increasing order. -/
def Correct (t : Tree n) : Prop :=
  ∀ f : Fin n → Fin n, Function.Injective f →
    ∀ a b : Fin n, a < b → f (eval t f a) < f (eval t f b)

/-- A binary tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_length_le : ∀ t : Tree n, (leaves t).length ≤ 2 ^ depth t
  | .leaf _ => by simp [leaves, depth]
  | .node _ _ l r => by
      have hl := leaves_length_le l
      have hr := leaves_length_le r
      simp only [leaves, depth, List.length_append]
      have h1 : 2 ^ depth l ≤ 2 ^ max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ depth r ≤ 2 ^ max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_succ]
      omega

/-- The leaf reached on any input is among the leaf labels. -/
theorem eval_mem_leaves : ∀ (t : Tree n) (f : Fin n → Fin n),
    eval t f ∈ leaves t
  | .leaf σ, _ => by simp [eval, leaves]
  | .node i j l r, f => by
      simp only [eval, leaves, List.mem_append]
      by_cases h : f i < f j
      · simp [h, eval_mem_leaves l f]
      · simp [h, eval_mem_leaves r f]

/-- Every permutation occurs as a leaf label of a correct tree:
feed the input whose sorted order is that permutation. -/
theorem mem_leaves_of_correct {t : Tree n} (ht : Correct t)
    (π : Equiv.Perm (Fin n)) : π ∈ leaves t := by
  have hσ : eval t (⇑π⁻¹) = π := by
    have hmono : StrictMono (⇑π⁻¹ ∘ eval t (⇑π⁻¹)) := by
      intro a b hab
      exact ht (⇑π⁻¹) π⁻¹.injective a b hab
    have hid := hmono.eq_id
    apply Equiv.ext
    intro a
    have ha := congrFun hid a
    simp only [Function.comp_apply, id_eq] at ha
    exact π.symm_apply_eq.mp ha
  rw [← hσ]
  exact eval_mem_leaves t _

/-- Counting bound: a correct sorting tree for `n` elements has
depth `d` with `Nat.factorial n ≤ 2 ^ d`. -/
theorem factorial_le_pow_depth {t : Tree n} (ht : Correct t) :
    Nat.factorial n ≤ 2 ^ depth t := by
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆
      (leaves t).toFinset := by
    intro π _
    simp [mem_leaves_of_correct ht π]
  calc Nat.factorial n = Fintype.card (Equiv.Perm (Fin n)) := by
          simp [Fintype.card_perm]
    _ ≤ (leaves t).toFinset.card := Finset.card_le_card hsub
    _ ≤ (leaves t).length := List.toFinset_card_le _
    _ ≤ 2 ^ depth t := leaves_length_le t

/-- The counting bound at `n = 23`: `2 ^ 74 < 23 ! ≤ 2 ^ 75`. -/
theorem counting_bound_23 : 2 ^ 74 < Nat.factorial 23 ∧ Nat.factorial 23 ≤ 2 ^ 75 := by
  constructor <;> norm_num [Nat.factorial]

/-- Main subcase: any correct sorting decision tree for 23 elements
has depth at least 75.  Whether depth 75 is attainable (the posed
target) is untouched. -/
theorem depth_ge_75_of_correct {t : Tree 23} (ht : Correct t) :
    75 ≤ depth t := by
  by_contra h
  have hd : depth t ≤ 74 := by omega
  have h1 := factorial_le_pow_depth ht
  have h2 : 2 ^ depth t ≤ 2 ^ 74 :=
    Nat.pow_le_pow_right (by norm_num) hd
  have h3 := counting_bound_23.1
  omega

/-- Ford–Johnson (merge insertion) worst-case comparison count
`∑ k, ⌈log₂ (3k/4)⌉`, in integer form. -/
def fjCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.clog 2 ((3 * (k + 1) + 3) / 4)

/-- Merge insertion sorts 23 elements with 76 comparisons by this
count, matching the known upper bound in the statement. -/
theorem fjCount_23 : fjCount 23 = 76 := by decide

/-- Combined form: counting lower bound 75, merge-insertion count
76; the gap is exactly the posed open question. -/
theorem main_subcase {t : Tree 23} (ht : Correct t) :
    75 ≤ depth t ∧ fjCount 23 = 76 :=
  ⟨depth_ge_75_of_correct ht, fjCount_23⟩

#print axioms leaves_length_le
#print axioms eval_mem_leaves
#print axioms mem_leaves_of_correct
#print axioms factorial_le_pow_depth
#print axioms counting_bound_23
#print axioms depth_ge_75_of_correct
#print axioms fjCount_23
#print axioms main_subcase

end Sort56
