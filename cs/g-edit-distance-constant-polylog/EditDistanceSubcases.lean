import Mathlib.Tactic

/-!
# g-edit-distance-constant-polylog — subcases (explicitly non-progress)

Stated problem: constant-factor approximation of edit distance in
`O(n polylog n)` time.  Own explicit definitions below; not claimed
as a proof of the posed target.  No approximation algorithm, running
time, or lower bound is formalised; only elementary shadows of the
exact distance that any such algorithm would have to estimate.

Genuine attempt (side probe, edit118_search.py, not formalised):
exact DP edit distance against a corresponding-block estimator
(split both strings into blocks of size `B`, sum exact block
distances) and a greedy one-step-lookahead alignment.  On random
mutated strings (60 trials each) the block estimator's mean ratio
to the true distance was `7.0`/`4.5`/`2.8` at `n = 100`, mutation
rate `0.05`, for `B = 5`/`10`/`20`, improving only to about `1.9`
at mutation rate `0.3`; the greedy estimator's mean ratio was
`2.2`–`3.3` with maxima up to `17`.  On adversarial families the
block estimator is unbounded at fixed true distance: inserting one
character at the front of a length-120 periodic string gives true
distance `1` but block estimates `49`/`25`/`13`, and a periodic
shift has true distance `2` but block estimates `48`/`24`/`12`.
So neither naive estimator is a constant-factor approximation, and
no near-linear algorithm or lower bound was found.
-/

namespace EditDistance

variable {α : Type*} [DecidableEq α]

/-- Exact Levenshtein edit distance, by the standard dynamic
programming recursion (delete, insert, substitute-or-match). -/
def ed : List α → List α → ℕ
  | [], b => b.length
  | a, [] => a.length
  | x :: a, y :: b =>
      min (min (ed a (y :: b) + 1) (ed (x :: a) b + 1))
        (ed a b + if x = y then 0 else 1)
termination_by a b => a.length + b.length

theorem ed_nil_left (b : List α) : ed [] b = b.length := by
  cases b <;> simp [ed]

theorem ed_nil_right (a : List α) : ed a [] = a.length := by
  cases a <;> simp [ed]

theorem ed_cons_cons (x y : α) (a b : List α) :
    ed (x :: a) (y :: b) =
      min (min (ed a (y :: b) + 1) (ed (x :: a) b + 1))
        (ed a b + if x = y then 0 else 1) := by simp [ed]

/-- Deleting the head costs at most one more than the rest. -/
theorem ed_cons_le (x : α) (a b : List α) :
    ed (x :: a) b ≤ ed a b + 1 := by
  cases b with
  | nil => simp [ed_nil_right]
  | cons y b =>
      rw [ed_cons_cons]
      exact le_trans (min_le_left _ _) (min_le_left _ _)

/-- Inserting a head character costs at most one more. -/
theorem ed_cons_right_le (y : α) (a b : List α) :
    ed a (y :: b) ≤ ed a b + 1 := by
  cases a with
  | nil => simp [ed_nil_left]
  | cons x a =>
      rw [ed_cons_cons]
      exact le_trans (min_le_left _ _) (min_le_right _ _)

/-- Matching equal heads is free. -/
theorem ed_cons_cons_self_le (x : α) (a b : List α) :
    ed (x :: a) (x :: b) ≤ ed a b := by
  rw [ed_cons_cons]
  simp

theorem ed_self (a : List α) : ed a a = 0 := by
  induction a with
  | nil => simp [ed_nil_left]
  | cons x a ih =>
      exact Nat.eq_zero_of_le_zero (ih ▸ ed_cons_cons_self_le x a a)

/-- The length difference is a lower bound: any estimator must
respect it, and it is the only bound a length-only summary gives. -/
theorem length_le_ed_add (a b : List α) :
    a.length ≤ b.length + ed a b ∧ b.length ≤ a.length + ed a b := by
  induction' h : a.length + b.length using Nat.strong_induction_on with n ih
    generalizing a b
  cases a with
  | nil => simp [ed_nil_left]
  | cons x a =>
      cases b with
      | nil => simp [ed_nil_right]
      | cons y b =>
          rw [ed_cons_cons]
          have h1 := ih (a.length + (y :: b).length) (by simp at h ⊢; omega) a (y :: b) rfl
          have h2 := ih ((x :: a).length + b.length) (by simp at h ⊢; omega) (x :: a) b rfl
          have h3 := ih (a.length + b.length) (by simp at h ⊢; omega) a b rfl
          simp only [List.length_cons] at h1 h2 h3 ⊢
          constructor <;> omega

theorem ed_eq_zero_iff (a b : List α) : ed a b = 0 ↔ a = b := by
  induction' h : a.length + b.length using Nat.strong_induction_on with n ih
    generalizing a b
  constructor
  · intro h0
    cases a with
    | nil =>
        rw [ed_nil_left] at h0
        cases b with
        | nil => rfl
        | cons y b => simp at h0
    | cons x a =>
        cases b with
        | nil =>
            rw [ed_nil_right] at h0
            simp at h0
        | cons y b =>
            rw [ed_cons_cons] at h0
            have hmin : ed a b + (if x = y then 0 else 1) = 0 := by
              have hX : 1 ≤ min (ed a (y :: b) + 1) (ed (x :: a) b + 1) := by omega
              omega
            by_cases hxy : x = y
            · subst hxy
              simp at hmin
              have := (ih (a.length + b.length) (by simp at h ⊢; omega) a b rfl).mp hmin
              rw [this]
            · simp [hxy] at hmin
  · intro h; rw [h]; exact ed_self b

/-- Symmetry of the exact distance. -/
theorem ed_symm (a b : List α) : ed a b = ed b a := by
  induction' h : a.length + b.length using Nat.strong_induction_on with n ih
    generalizing a b
  cases a with
  | nil => rw [ed_nil_left, ed_nil_right]
  | cons x a =>
      cases b with
      | nil => rw [ed_nil_right, ed_nil_left]
      | cons y b =>
          rw [ed_cons_cons, ed_cons_cons,
            ih (a.length + (y :: b).length) (by simp at h ⊢; omega) a (y :: b) rfl,
            ih ((x :: a).length + b.length) (by simp at h ⊢; omega) (x :: a) b rfl,
            ih (a.length + b.length) (by simp at h ⊢; omega) a b rfl]
          by_cases hxy : x = y
          · subst hxy; simp [min_comm]
          · have hyx : ¬ y = x := fun h' => hxy h'.symm
            simp [hxy, hyx, min_comm]

/-- Substituting everything and inserting/deleting the remainder:
the distance never exceeds the longer length. -/
theorem ed_le_max_length (a b : List α) :
    ed a b ≤ max a.length b.length := by
  induction' h : a.length + b.length using Nat.strong_induction_on with n ih
    generalizing a b
  cases a with
  | nil => simp [ed_nil_left]
  | cons x a =>
      cases b with
      | nil => simp [ed_nil_right]
      | cons y b =>
          rw [ed_cons_cons]
          have h3 := ih (a.length + b.length) (by simp at h ⊢; omega) a b rfl
          simp only [List.length_cons] at h3 ⊢
          by_cases hxy : x = y
          · simp [hxy]
            omega
          · simp [hxy]
            omega

/-- Appending corresponding blocks: the exact distance of the
concatenations is at most the sum of the block distances.  This is
the inequality a block estimator would need in the other direction,
which the side probe shows fails badly. -/
theorem ed_append_le (a b c d : List α) :
    ed (a ++ c) (b ++ d) ≤ ed a b + ed c d := by
  induction' h : a.length + b.length using Nat.strong_induction_on with n ih
    generalizing a b
  cases a with
  | nil =>
      simp only [List.nil_append]
      calc ed c (b ++ d) ≤ ed [] b + ed c d := by
            rw [ed_nil_left]
            clear h ih n
            induction b with
            | nil => simp
            | cons y b ihb =>
                calc ed c (y :: (b ++ d)) ≤ ed c (b ++ d) + 1 :=
                      ed_cons_right_le y c (b ++ d)
                  _ ≤ (b.length + ed c d) + 1 := Nat.add_le_add_right ihb 1
                  _ = (y :: b).length + ed c d := by simp; omega
        _ = ed [] b + ed c d := rfl
  | cons x a =>
      cases b with
      | nil =>
          simp only [List.nil_append, List.cons_append]
          calc ed (x :: (a ++ c)) d ≤ ed (a ++ c) d + 1 := ed_cons_le x (a ++ c) d
            _ ≤ (ed a [] + ed c d) + 1 := by
                have := ih (a.length + ([] : List α).length)
                  (by simp at h ⊢; omega) a [] rfl
                simp only [List.nil_append] at this
                omega
            _ = ed (x :: a) [] + ed c d := by
                rw [ed_nil_right, ed_nil_right]; simp; omega
      | cons y b =>
          simp only [List.cons_append]
          rw [ed_cons_cons]
          have h1 := ih (a.length + (y :: b).length) (by simp at h ⊢; omega) a (y :: b) rfl
          have h2 := ih ((x :: a).length + b.length) (by simp at h ⊢; omega) (x :: a) b rfl
          have h3 := ih (a.length + b.length) (by simp at h ⊢; omega) a b rfl
          simp only [List.cons_append] at h1 h2
          have heq := ed_cons_cons x y a b
          omega

/-- A one-character insertion at the front of a periodic string:
true distance `1`, while any fixed-block decomposition that
misaligns pays per block (side probe).  Small case by `decide`. -/
theorem insert_front_example :
    ed [0, 1, 0, 1, 0, 1] [2, 0, 1, 0, 1, 0, 1] = 1 := by
  decide +kernel

theorem main_subcase (a b : List α) :
    (ed a b = 0 ↔ a = b) ∧ ed a b = ed b a ∧
      a.length ≤ b.length + ed a b ∧ b.length ≤ a.length + ed a b ∧
      ed a b ≤ max a.length b.length ∧
      ∀ c d : List α, ed (a ++ c) (b ++ d) ≤ ed a b + ed c d :=
  ⟨ed_eq_zero_iff a b, ed_symm a b, (length_le_ed_add a b).1,
    (length_le_ed_add a b).2, ed_le_max_length a b,
    fun c d => ed_append_le a b c d⟩

#print axioms ed_nil_left
#print axioms ed_nil_right
#print axioms ed_cons_le
#print axioms ed_cons_right_le
#print axioms ed_cons_cons_self_le
#print axioms ed_self
#print axioms length_le_ed_add
#print axioms ed_eq_zero_iff
#print axioms ed_symm
#print axioms ed_le_max_length
#print axioms ed_append_le
#print axioms insert_front_example
#print axioms main_subcase

end EditDistance
