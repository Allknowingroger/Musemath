import Mathlib.Tactic

/-!
# Adaptive group testing: the counting bound and exact small cases

Iteration 47, Left to Solve biology problem
`group-testing-hu-hwang-wang-cutoff` (Hu–Hwang–Wang cutoff conjecture:
`M(d, n) = n - 1` whenever `0 < d < n` and `n ≤ 3d`, where `M(d, n)` is
the minimax number of adaptive tests identifying exactly `d` defectives
among `n` items).

Honest scope: this file does **not** prove the conjecture for any new
constant `c > 21/8`, does not settle any of the listed warm-up cases
`(d, n) = (2,6), (3,8), (3,9), (4,11), (4,12)`, and does not refute the
conjecture. It is explicitly non-progress against the open problem.

What is proved, for an explicit decision-tree model of adaptive
algorithms (each internal node tests a subset, branching on whether the
test contains a defective; leaves output the identified set):

1. `counting_bound`: a correct tree of depth `t` for `d` defectives
   among `n` items satisfies `Nat.choose n d ≤ 2 ^ t`.
2. `depth_ge_of_counting`: if `2 ^ (n - 2) < Nat.choose n d`, every
   correct tree has depth at least `n - 1`, i.e. no adaptive algorithm
   beats individual testing. This applies to
   `(d, n) = (1,3), (2,4), (2,5), (3,6), (3,7), (4,8)`, all with
   `n ≤ 3d` (`depth_ge_1_3`, …, `depth_ge_4_8`); combined with the
   brief's individual-testing upper bound `M(d, n) ≤ n - 1` (not
   formalised here in general) these pairs have `M(d, n) = n - 1`.
3. `exact_2_4`: in the tree model the case `(d, n) = (2, 4)` is exact
   outright: every correct tree has depth `≥ 3`, and an explicit
   depth-`3` tree (individual testing of the first three items) is
   correct.
4. `counting_insufficient_2_6`: the counting bound alone cannot settle
   the first listed warm-up case, since `Nat.choose 6 2 = 15 ≤ 16`.
-/

namespace GroupTesting

/-- An adaptive group-testing algorithm as a decision tree: a leaf
outputs the identified defective set; a node tests a subset and branches
on positive (contains a defective) versus negative. -/
inductive Tree (n : ℕ) where
  | leaf : Finset (Fin n) → Tree n
  | node : Finset (Fin n) → Tree n → Tree n → Tree n
deriving DecidableEq

/-- Worst-case number of tests. -/
def depth : Tree n → ℕ
  | .leaf _ => 0
  | .node _ p q => max (depth p) (depth q) + 1

/-- The answers output at the leaves. -/
def leaves : Tree n → List (Finset (Fin n))
  | .leaf a => [a]
  | .node _ p q => leaves p ++ leaves q

/-- Run the algorithm against defective set `D`. -/
def eval : Tree n → Finset (Fin n) → Finset (Fin n)
  | .leaf a, _ => a
  | .node T p q, D => if T ∩ D ≠ ∅ then eval p D else eval q D

/-- The tree identifies every defective set of size `d`. -/
def Correct (t : Tree n) (d : ℕ) : Prop :=
  ∀ D : Finset (Fin n), D.card = d → eval t D = D

theorem leaves_length_le (t : Tree n) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | leaf a => simp [leaves, depth]
  | node T p q ihp ihq =>
      simp only [leaves, depth, List.length_append]
      have h1 : 2 ^ depth p ≤ 2 ^ max (depth p) (depth q) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ depth q ≤ 2 ^ max (depth p) (depth q) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      calc (leaves p).length + (leaves q).length
          ≤ 2 ^ max (depth p) (depth q) + 2 ^ max (depth p) (depth q) :=
            Nat.add_le_add (le_trans ihp h1) (le_trans ihq h2)
        _ = 2 ^ (max (depth p) (depth q) + 1) := by ring

theorem eval_mem_leaves (t : Tree n) (D : Finset (Fin n)) :
    eval t D ∈ leaves t := by
  induction t with
  | leaf a => simp [eval, leaves]
  | node T p q ihp ihq =>
      simp only [eval, leaves, List.mem_append]
      by_cases h : T ∩ D ≠ ∅ <;> simp [h, ihp, ihq]

/-- Counting bound: `C(n, d) ≤ 2 ^ depth` for every correct tree. -/
theorem counting_bound {t : Tree n} {d : ℕ} (ht : Correct t d) :
    Nat.choose n d ≤ 2 ^ depth t := by
  classical
  set cand := Finset.powersetCard d (Finset.univ : Finset (Fin n)) with hcand
  have hcard : cand.card = Nat.choose n d := by
    rw [hcand, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmaps : Set.MapsTo (eval t) cand (leaves t).toFinset := by
    intro D _
    exact List.mem_toFinset.mpr (eval_mem_leaves t D)
  have hinj : Set.InjOn (eval t) cand := by
    intro a ha b hb hab
    have ha' : a.card = d := (Finset.mem_powersetCard.mp ha).2
    have hb' : b.card = d := (Finset.mem_powersetCard.mp hb).2
    rw [ht a ha', ht b hb'] at hab
    exact hab
  calc Nat.choose n d = cand.card := hcard.symm
    _ ≤ (leaves t).toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ (leaves t).length := List.toFinset_card_le _
    _ ≤ 2 ^ depth t := leaves_length_le t

/-- If counting rules out depth `≤ n - 2`, no adaptive algorithm beats
individual testing: every correct tree has depth at least `n - 1`. -/
theorem depth_ge_of_counting {t : Tree n} {d : ℕ} (ht : Correct t d)
    (h : 2 ^ (n - 2) < Nat.choose n d) : n - 1 ≤ depth t := by
  by_contra hlt
  push Not at hlt
  have hle : depth t ≤ n - 2 := by omega
  have hpow : 2 ^ depth t ≤ 2 ^ (n - 2) :=
    Nat.pow_le_pow_right (by norm_num) hle
  exact absurd (le_trans (counting_bound ht) hpow) (not_le.mpr h)

theorem depth_ge_1_3 {t : Tree 3} (ht : Correct t 1) : 2 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

theorem depth_ge_2_4 {t : Tree 4} (ht : Correct t 2) : 3 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

theorem depth_ge_2_5 {t : Tree 5} (ht : Correct t 2) : 4 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

theorem depth_ge_3_6 {t : Tree 6} (ht : Correct t 3) : 5 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

theorem depth_ge_3_7 {t : Tree 7} (ht : Correct t 3) : 6 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

theorem depth_ge_4_8 {t : Tree 8} (ht : Correct t 4) : 7 ≤ depth t :=
  depth_ge_of_counting ht (by decide)

/-- Individual testing of items `0, 1, 2` for `(d, n) = (2, 4)`. -/
def tree24 : Tree 4 :=
  .node {0}
    (.node {1} (.leaf {0, 1})
      (.node {2} (.leaf {0, 2}) (.leaf {0, 3})))
    (.node {1}
      (.node {2} (.leaf {1, 2}) (.leaf {1, 3}))
      (.node {2} (.leaf {2, 3}) (.leaf ∅)))

theorem tree24_depth : depth tree24 = 3 := by decide

theorem tree24_correct : Correct tree24 2 := by
  intro D hD
  fin_cases D <;> simp_all [tree24, eval] <;> decide

/-- Exact value in the tree model for `(d, n) = (2, 4)`: minimax depth
is `3 = n - 1`. -/
theorem exact_2_4 :
    (∀ t : Tree 4, Correct t 2 → 3 ≤ depth t) ∧
      ∃ t : Tree 4, Correct t 2 ∧ depth t = 3 :=
  ⟨fun _ ht => depth_ge_2_4 ht, tree24, tree24_correct, tree24_depth⟩

/-- Counting alone cannot settle the warm-up case `(d, n) = (2, 6)`. -/
theorem counting_insufficient_2_6 : ¬ 2 ^ (6 - 2) < Nat.choose 6 2 := by
  decide

end GroupTesting

#print axioms GroupTesting.counting_bound
#print axioms GroupTesting.depth_ge_of_counting
#print axioms GroupTesting.depth_ge_1_3
#print axioms GroupTesting.depth_ge_2_4
#print axioms GroupTesting.depth_ge_2_5
#print axioms GroupTesting.depth_ge_3_6
#print axioms GroupTesting.depth_ge_3_7
#print axioms GroupTesting.depth_ge_4_8
#print axioms GroupTesting.tree24_correct
#print axioms GroupTesting.exact_2_4
#print axioms GroupTesting.counting_insufficient_2_6
