import Mathlib.Tactic

/-!
Non-progress subcases for `tree-evaluation-in-l`, under own
explicit definitions.  The posed question -- whether tree
evaluation is in logspace (catalogue known: space
`O(log n * log log n)`, Cook--Mertz; catalytic variants) -- is
untouched.  What is proved here is only the elementary calculus
around it: evaluation of a full binary tree under a binary
operation, size/height/leaf counting, the Sethi--Ullman register
(pebbling) number and its behaviour on complete trees (exactly
`height + 1`) and combs (at most two despite unbounded height),
the register number bounded by `height + 1` in general, value
range preservation, configuration counting for `s`-bit memory,
and the scale arithmetic separating `log n` from
`log n * log log n`.
-/

namespace TreeEvalSubcases

/-- A full binary evaluation tree with natural-number leaf values. -/
inductive Tree where
  | leaf : ℕ → Tree
  | node : Tree → Tree → Tree

/-- Evaluate a tree under a binary operation `f`. -/
def eval (f : ℕ → ℕ → ℕ) : Tree → ℕ
  | .leaf a => a
  | .node l r => f (eval f l) (eval f r)

/-- Number of nodes. -/
def size : Tree → ℕ
  | .leaf _ => 1
  | .node l r => size l + size r + 1

/-- Number of leaves. -/
def leaves : Tree → ℕ
  | .leaf _ => 1
  | .node l r => leaves l + leaves r

/-- Height: a leaf has height zero. -/
def height : Tree → ℕ
  | .leaf _ => 0
  | .node l r => max (height l) (height r) + 1

/-- Sethi--Ullman register number: registers needed to evaluate
the tree keeping intermediate values, optimal order. -/
def reg : Tree → ℕ
  | .leaf _ => 1
  | .node l r => if reg l = reg r then reg l + 1 else max (reg l) (reg r)

/-- The complete binary tree of height `h`, all leaves zero. -/
def complete : ℕ → Tree
  | 0 => .leaf 0
  | h + 1 => .node (complete h) (complete h)

/-- A comb: a spine of `n` nodes, each with a leaf on the left. -/
def comb : ℕ → Tree
  | 0 => .leaf 0
  | n + 1 => .node (.leaf 0) (comb n)

/-- Every leaf value is below `k`. -/
def LeavesLt (k : ℕ) : Tree → Prop
  | .leaf a => a < k
  | .node l r => LeavesLt k l ∧ LeavesLt k r

theorem eval_leaf (f : ℕ → ℕ → ℕ) (a : ℕ) : eval f (.leaf a) = a := rfl

theorem eval_node (f : ℕ → ℕ → ℕ) (l r : Tree) :
    eval f (.node l r) = f (eval f l) (eval f r) := rfl

/-- If `f` preserves the range below `k` and every leaf is below
`k`, the evaluated value is below `k`: values stay small. -/
theorem eval_lt {f : ℕ → ℕ → ℕ} {k : ℕ}
    (hf : ∀ a b, a < k → b < k → f a b < k) :
    ∀ t : Tree, LeavesLt k t → eval f t < k
  | .leaf _a, h => h
  | .node l r, h => hf _ _ (eval_lt hf l h.1) (eval_lt hf r h.2)

/-- Evaluation depends only on the operation's values on the
values that actually arise; in particular equal operations give
equal evaluations. -/
theorem eval_congr {f g : ℕ → ℕ → ℕ} (h : ∀ a b, f a b = g a b) :
    ∀ t : Tree, eval f t = eval g t
  | .leaf _ => rfl
  | .node l r => by simp [eval, eval_congr h l, eval_congr h r, h]

theorem size_pos : ∀ t : Tree, 0 < size t
  | .leaf _ => by simp [size]
  | .node l r => by simp [size]

/-- A full binary tree: nodes plus one is twice the leaves. -/
theorem size_add_one_eq_two_mul_leaves :
    ∀ t : Tree, size t + 1 = 2 * leaves t
  | .leaf _ => rfl
  | .node l r => by
      have hl := size_add_one_eq_two_mul_leaves l
      have hr := size_add_one_eq_two_mul_leaves r
      simp [size, leaves]; omega

theorem height_lt_size : ∀ t : Tree, height t < size t
  | .leaf _ => by simp [height, size]
  | .node l r => by
      have hl := height_lt_size l
      have hr := height_lt_size r
      have hpl := size_pos l
      have hpr := size_pos r
      simp [height, size]
      omega

/-- Size is at most exponential in height: a tree of height `h`
has `size + 1 ≤ 2 ^ (h + 1)`, so height is at least logarithmic
in size. -/
theorem size_add_one_le_two_pow_height_add_one :
    ∀ t : Tree, size t + 1 ≤ 2 ^ (height t + 1)
  | .leaf _ => by simp [size, height]
  | .node l r => by
      have hl := size_add_one_le_two_pow_height_add_one l
      have hr := size_add_one_le_two_pow_height_add_one r
      have h1 : 2 ^ (height l + 1) ≤ 2 ^ (max (height l) (height r) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (height r + 1) ≤ 2 ^ (max (height l) (height r) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [size, height, pow_succ]
      omega

theorem reg_pos : ∀ t : Tree, 1 ≤ reg t
  | .leaf _ => le_refl 1
  | .node l r => by
      have hl := reg_pos l
      have hr := reg_pos r
      simp [reg]
      split <;> omega

/-- The register number never exceeds `height + 1`: the naive
stack bound. -/
theorem reg_le_height_add_one : ∀ t : Tree, reg t ≤ height t + 1
  | .leaf _ => le_refl 1
  | .node l r => by
      have hl := reg_le_height_add_one l
      have hr := reg_le_height_add_one r
      simp [reg, height]
      split <;> omega

theorem height_complete : ∀ h : ℕ, height (complete h) = h
  | 0 => rfl
  | h + 1 => by simp [complete, height, height_complete h]

theorem size_complete_add_one : ∀ h : ℕ, size (complete h) + 1 = 2 ^ (h + 1)
  | 0 => rfl
  | h + 1 => by
      have ih := size_complete_add_one h
      simp [complete, size, pow_succ]
      omega

/-- Complete trees are the worst case for registers: exactly
`height + 1`, i.e. logarithmic in the number of nodes. -/
theorem reg_complete : ∀ h : ℕ, reg (complete h) = h + 1
  | 0 => rfl
  | h + 1 => by simp [complete, reg, reg_complete h]

theorem height_comb : ∀ n : ℕ, height (comb n) = n
  | 0 => rfl
  | n + 1 => by simp [comb, height, height_comb n]

/-- Combs have unbounded height but register number at most two:
height alone does not force space. -/
theorem reg_comb_le_two : ∀ n : ℕ, reg (comb n) ≤ 2
  | 0 => by simp [comb, reg]
  | n + 1 => by
      have ih := reg_comb_le_two n
      have hp := reg_pos (comb n)
      show (if 1 = reg (comb n) then 2 else max 1 (reg (comb n))) ≤ 2
      split_ifs <;> omega

/-- An `s`-bit memory has exactly `2 ^ s` configurations. -/
theorem card_configs (s : ℕ) :
    Fintype.card (Fin s → Bool) = 2 ^ s := by
  simp

/-- Scale arithmetic: `log n * log log n` eventually exceeds any
constant multiple of `log n` (here with `k = log n`). -/
theorem scale_window (C : ℕ) : ∃ k : ℕ, C * k < k * Nat.log 2 k := by
  refine ⟨2 ^ (C + 1), ?_⟩
  rw [Nat.log_pow (by norm_num)]
  have hpos : 0 < 2 ^ (C + 1) := pow_pos (by norm_num) _
  nlinarith [hpos]

theorem main_subcase :
    (∀ h : ℕ, reg (complete h) = h + 1 ∧ height (complete h) = h ∧
      size (complete h) + 1 = 2 ^ (h + 1)) ∧
    (∀ n : ℕ, reg (comb n) ≤ 2 ∧ height (comb n) = n) ∧
    (∀ t : Tree, reg t ≤ height t + 1 ∧
      size t + 1 ≤ 2 ^ (height t + 1) ∧
      size t + 1 = 2 * leaves t) := by
  refine ⟨fun h => ⟨reg_complete h, height_complete h,
    size_complete_add_one h⟩,
    fun n => ⟨reg_comb_le_two n, height_comb n⟩,
    fun t => ⟨reg_le_height_add_one t,
      size_add_one_le_two_pow_height_add_one t,
      size_add_one_eq_two_mul_leaves t⟩⟩

#print axioms eval_leaf
#print axioms eval_node
#print axioms eval_lt
#print axioms eval_congr
#print axioms size_pos
#print axioms size_add_one_eq_two_mul_leaves
#print axioms height_lt_size
#print axioms size_add_one_le_two_pow_height_add_one
#print axioms reg_pos
#print axioms reg_le_height_add_one
#print axioms height_complete
#print axioms size_complete_add_one
#print axioms reg_complete
#print axioms height_comb
#print axioms reg_comb_le_two
#print axioms card_configs
#print axioms scale_window
#print axioms main_subcase

end TreeEvalSubcases
