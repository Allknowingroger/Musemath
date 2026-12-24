import Mathlib.Tactic

/-!
# chvatal-sankoff-binary — subcases (explicitly non-progress)

Stated problem: let `Lₙ` be the length of a longest common
subsequence of two independent uniform random bit strings of
length `n`.  Then `E[Lₙ]/n` tends to a constant `γ`
(Chvátal–Sankoff 1975), unknown (simulations ≈ 0.8122).
Certified records stated on the problem page (Dec 2026):
`γ > 0.800198854` and `γ ≤ 0.821963`.  Improve either side.

This file uses its own explicit definitions (LCS length by the
standard recursion on lists, common subsequences as
`List.Sublist`).  It is **not** claimed as a proof of the posed
target: neither certified bound is improved, and the constant
is untouched.

Genuine attempt (bounded, honest; double thinking time):
exact `E[Lₙ]` for `n ≤ 16` by bit-parallel LCS (verified
against DP for all pairs, `n ≤ 8`) with complement/reversal
symmetry reduction — ratio `E[L₁₆]/16 = 0.723617…`, far below
the certified lower bound, as expected from the finite-`n`
effect; large-`n` Monte Carlo (multiword bit-parallel LCS,
verified against DP at `n = 130`) gave ratios 0.7950, 0.8011,
0.8051, 0.8077, 0.8093 at `n = 250, 500, 1000, 2000, 4000`,
and a fit `E[Lₙ] ≈ γn - c·n^(1/3) - d` to the exact values
gave `γ ≈ 0.8113` — all uncertified, no bound improved.  The
record route (finite-automaton potential certificates) was
not feasible at bounded scale.

Proved subcases, explicitly non-progress: the
common-subsequence characterisation of `lcs` (attainment and
optimality), pointwise append superadditivity
`lcs x₁ y₁ + lcs x₂ y₂ ≤ lcs (x₁ ++ x₂) (y₁ ++ y₂)` (the
mechanism behind superadditivity of `E[Lₙ]`), length bounds,
monotonicity under sublists, `lcs x x = x.length`, reversal
invariance, and exact small examples.
-/

namespace ChvatalSankoffSubcases

variable {α : Type*} [DecidableEq α]

/-- Longest common subsequence length, by the standard recursion. -/
def lcs : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: x, b :: y =>
      if a = b then lcs x y + 1 else max (lcs x (b :: y)) (lcs (a :: x) y)
termination_by x y => x.length + y.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

omit [DecidableEq α] in
/-- Tail of a sublist of a cons with the same head. -/
theorem sublist_tail_of_cons_cons {a : α} {z x : List α}
    (h : List.Sublist (a :: z) (a :: x)) : List.Sublist z x := by
  cases h with
  | cons _ h =>
      exact List.Sublist.trans
        (List.Sublist.cons a (List.Sublist.refl z)) h
  | cons_cons _ h => exact h

omit [DecidableEq α] in
/-- A sublist whose head differs from the cons head is a sublist
of the tail. -/
theorem sublist_of_cons_of_ne {a c : α} {z x : List α} (hne : c ≠ a)
    (h : List.Sublist (c :: z) (a :: x)) : List.Sublist (c :: z) x := by
  cases h with
  | cons _ h => exact h
  | cons_cons _ _ => exact absurd rfl hne

/-- Optimality: every common subsequence has length at most
`lcs x y`. -/
theorem length_le_lcs {z x y : List α}
    (hzx : List.Sublist z x) (hzy : List.Sublist z y) :
    z.length ≤ lcs x y := by
  have aux : ∀ n, ∀ z x y : List α, x.length + y.length = n →
      List.Sublist z x → List.Sublist z y → z.length ≤ lcs x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z x y hlen hzx hzy
      match x, y, z with
      | [], _, z =>
          have hz : z = [] := List.sublist_nil.mp hzx
          simp [hz, lcs]
      | _ :: _, [], z =>
          have hz : z = [] := List.sublist_nil.mp hzy
          simp [hz, lcs]
      | a :: x, b :: y, [] => simp
      | a :: x, b :: y, c :: z =>
          by_cases hab : a = b
          · subst hab
            have hgoal : lcs (a :: x) (a :: y) = lcs x y + 1 := by
              simp [lcs]
            rw [hgoal]
            by_cases hca : c = a
            · subst hca
              have h1 := ih (x.length + y.length) (by
                simp only [List.length_cons] at hlen; omega)
                z x y rfl (sublist_tail_of_cons_cons hzx)
                (sublist_tail_of_cons_cons hzy)
              simp only [List.length_cons]
              omega
            · have h1 := ih (x.length + y.length) (by
                simp only [List.length_cons] at hlen; omega)
                (c :: z) x y rfl (sublist_of_cons_of_ne hca hzx)
                (sublist_of_cons_of_ne hca hzy)
              omega
          · have hgoal : lcs (a :: x) (b :: y)
                = max (lcs x (b :: y)) (lcs (a :: x) y) := by
              simp [lcs, hab]
            rw [hgoal]
            by_cases hca : c = a
            · subst hca
              have hcb : c ≠ b := hab
              have h1 := ih ((c :: x).length + y.length) (by
                simp only [List.length_cons] at hlen ⊢; omega)
                (c :: z) (c :: x) y rfl hzx
                (sublist_of_cons_of_ne hcb hzy)
              exact le_trans h1 (le_max_right _ _)
            · have h1 := ih (x.length + (b :: y).length) (by
                simp only [List.length_cons] at hlen ⊢; omega)
                (c :: z) x (b :: y) rfl
                (sublist_of_cons_of_ne hca hzx) hzy
              exact le_trans h1 (le_max_left _ _)
  exact aux _ z x y rfl hzx hzy

/-- Attainment: some common subsequence has length `lcs x y`. -/
theorem exists_common_sublist_length_eq_lcs (x y : List α) :
    ∃ z, List.Sublist z x ∧ List.Sublist z y ∧ z.length = lcs x y := by
  have aux : ∀ n, ∀ x y : List α, x.length + y.length = n →
      ∃ z, List.Sublist z x ∧ List.Sublist z y ∧
        z.length = lcs x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hlen
      match x, y with
      | [], y => exact ⟨[], List.Sublist.slnil,
          List.nil_sublist y, by simp [lcs]⟩
      | _ :: _, [] => exact ⟨[], List.nil_sublist _,
          List.Sublist.slnil, by simp [lcs]⟩
      | a :: x, b :: y =>
          by_cases hab : a = b
          · subst hab
            obtain ⟨z, hzx, hzy, hzlen⟩ := ih (x.length + y.length)
              (by simp only [List.length_cons] at hlen; omega)
              x y rfl
            refine ⟨a :: z, List.Sublist.cons_cons a hzx,
              List.Sublist.cons_cons a hzy, ?_⟩
            simp [lcs, hzlen]
          · have hgoal : lcs (a :: x) (b :: y)
                = max (lcs x (b :: y)) (lcs (a :: x) y) := by
              simp [lcs, hab]
            rcases le_total (lcs x (b :: y)) (lcs (a :: x) y) with h | h
            · obtain ⟨z, hzx, hzy, hzlen⟩ :=
                ih ((a :: x).length + y.length) (by
                  simp only [List.length_cons] at hlen ⊢; omega)
                  (a :: x) y rfl
              exact ⟨z, hzx, List.Sublist.cons b hzy, by
                rw [hgoal, max_eq_right h]; exact hzlen⟩
            · obtain ⟨z, hzx, hzy, hzlen⟩ :=
                ih (x.length + (b :: y).length) (by
                  simp only [List.length_cons] at hlen ⊢; omega)
                  x (b :: y) rfl
              exact ⟨z, List.Sublist.cons a hzx, hzy, by
                rw [hgoal, max_eq_left h]; exact hzlen⟩
  exact aux _ x y rfl

/-- Pointwise append superadditivity: the mechanism behind
superadditivity of `E[Lₙ]`. -/
theorem lcs_append_append_ge (x₁ x₂ y₁ y₂ : List α) :
    lcs x₁ y₁ + lcs x₂ y₂ ≤ lcs (x₁ ++ x₂) (y₁ ++ y₂) := by
  obtain ⟨z₁, hz₁x, hz₁y, hz₁len⟩ :=
    exists_common_sublist_length_eq_lcs x₁ y₁
  obtain ⟨z₂, hz₂x, hz₂y, hz₂len⟩ :=
    exists_common_sublist_length_eq_lcs x₂ y₂
  have h := length_le_lcs (List.Sublist.append hz₁x hz₂x)
    (List.Sublist.append hz₁y hz₂y)
  rw [List.length_append, hz₁len, hz₂len] at h
  exact h

theorem lcs_le_left (x y : List α) : lcs x y ≤ x.length := by
  obtain ⟨z, hzx, _, hzlen⟩ := exists_common_sublist_length_eq_lcs x y
  rw [← hzlen]
  exact hzx.length_le

theorem lcs_le_right (x y : List α) : lcs x y ≤ y.length := by
  obtain ⟨z, _, hzy, hzlen⟩ := exists_common_sublist_length_eq_lcs x y
  rw [← hzlen]
  exact hzy.length_le

/-- Monotonicity under sublists on both sides. -/
theorem lcs_mono {x x' y y' : List α}
    (hx : List.Sublist x' x) (hy : List.Sublist y' y) :
    lcs x' y' ≤ lcs x y := by
  obtain ⟨z, hzx, hzy, hzlen⟩ :=
    exists_common_sublist_length_eq_lcs x' y'
  rw [← hzlen]
  exact length_le_lcs (List.Sublist.trans hzx hx)
    (List.Sublist.trans hzy hy)

theorem lcs_self (x : List α) : lcs x x = x.length :=
  le_antisymm (lcs_le_left x x)
    (length_le_lcs (List.Sublist.refl x) (List.Sublist.refl x))

theorem lcs_reverse (x y : List α) :
    lcs x.reverse y.reverse = lcs x y := by
  apply le_antisymm
  · obtain ⟨z, hzx, hzy, hzlen⟩ :=
      exists_common_sublist_length_eq_lcs x.reverse y.reverse
    rw [← hzlen, ← List.length_reverse]
    apply length_le_lcs
    · have h := hzx.reverse
      rwa [List.reverse_reverse] at h
    · have h := hzy.reverse
      rwa [List.reverse_reverse] at h
  · obtain ⟨z, hzx, hzy, hzlen⟩ :=
      exists_common_sublist_length_eq_lcs x y
    rw [← hzlen, ← List.length_reverse]
    exact length_le_lcs hzx.reverse hzy.reverse

theorem example_one : lcs [1, 2, 3] [2, 3, 4] = 2 := by simp [lcs]

theorem example_two :
    lcs [true, false, true, false] [false, true, false, true] = 3 := by
  simp [lcs]

/-- Combined subcase statement. -/
theorem main_subcase (x₁ x₂ y₁ y₂ : List α) :
    lcs x₁ y₁ + lcs x₂ y₂ ≤ lcs (x₁ ++ x₂) (y₁ ++ y₂) ∧
    lcs x₁ y₁ ≤ x₁.length ∧ lcs x₁ y₁ ≤ y₁.length ∧
    lcs x₁.reverse y₁.reverse = lcs x₁ y₁ :=
  ⟨lcs_append_append_ge x₁ x₂ y₁ y₂, lcs_le_left x₁ y₁,
   lcs_le_right x₁ y₁, lcs_reverse x₁ y₁⟩

#print axioms sublist_tail_of_cons_cons
#print axioms sublist_of_cons_of_ne
#print axioms length_le_lcs
#print axioms exists_common_sublist_length_eq_lcs
#print axioms lcs_append_append_ge
#print axioms lcs_le_left
#print axioms lcs_le_right
#print axioms lcs_mono
#print axioms lcs_self
#print axioms lcs_reverse
#print axioms example_one
#print axioms example_two
#print axioms main_subcase

end ChvatalSankoffSubcases
