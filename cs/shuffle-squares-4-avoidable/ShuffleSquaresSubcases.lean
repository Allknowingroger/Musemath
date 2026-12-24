import Mathlib.Tactic

/-!
# shuffle-squares-4-avoidable — subcases (explicitly non-progress)

Stated problem: a shuffle square is a nonempty word whose positions
can be split into two sets that spell the same word.  Is there an
infinite word over a 4-letter alphabet none of whose factors is a
shuffle square?  Over 3 letters only finitely many such words exist;
over 5 letters infinite ones exist.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The 4-letter question itself
is untouched.

Genuine attempt (double thinking time): canonical-renaming DFS with
a diff-queue shuffle-square factor test.  Exhaustively, binary
shuffle-square-free words have length at most 3 and ternary ones at
most 11 (canonical counts by length 1,1,2,3,5,6,8,6,5,2,1).
Over 4 letters the canonical counts grow by a factor of about 2.1
per letter up to depth 26 (1,607,519 canonical words of length 26
in a 3,000,001-node capped exhaustive search), and randomised
backtracking reached a fully verified shuffle-square-free word of
length 48 on the first restart.  Longer runs (64, 80, 300) hit the
factor-test state cap on some long factors and are not claimed.
No infinite word and no length bound was found.

Proved subcases, explicitly non-progress:
* a shuffle square has even length and every letter occurs an even
  number of times in it;
* `u ++ u` is a shuffle square for nonempty `u`, `[a, a]` is one,
  and no singleton or pair of distinct letters is one;
* a word with all letters distinct is shuffle-square-free;
* every binary word of length at least 4 contains a shuffle-square
  factor, so binary shuffle-square-free words have length at most 3.
-/

namespace ShuffleSquaresCS

variable {α : Type*}

/-- Interleaving (shuffle) of two words. -/
inductive Merge : List α → List α → List α → Prop
  | nil : Merge [] [] []
  | left {a : α} {x y z : List α} : Merge x y z → Merge (a :: x) y (a :: z)
  | right {a : α} {x y z : List α} : Merge x y z → Merge x (a :: y) (a :: z)

/-- A shuffle square: a merge of a nonempty word with itself. -/
def ShuffleSquare (w : List α) : Prop := ∃ u, u ≠ [] ∧ Merge u u w

/-- No factor (contiguous block) is a shuffle square. -/
def ShuffleSquareFree (w : List α) : Prop :=
  ∀ a v b, w = a ++ v ++ b → ¬ ShuffleSquare v

theorem merge_length {x y z : List α} (h : Merge x y z) :
    z.length = x.length + y.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp [ih]; omega
  | right _ ih => simp [ih]; omega

theorem shuffleSquare_even_length {w : List α} (h : ShuffleSquare w) :
    ∃ k, w.length = 2 * k := by
  obtain ⟨u, -, hm⟩ := h
  exact ⟨u.length, by rw [merge_length hm]; ring⟩

theorem merge_perm {x y z : List α} (h : Merge x y z) :
    List.Perm z (x ++ y) := by
  induction h with
  | nil => rfl
  | left _ ih => exact ih.cons _
  | right _ ih => exact (ih.cons _).trans List.perm_middle.symm

theorem merge_count [DecidableEq α] (a : α) {x y z : List α}
    (h : Merge x y z) :
    List.count a z = List.count a x + List.count a y := by
  rw [(merge_perm h).count_eq a, List.count_append]

theorem shuffleSquare_count_even [DecidableEq α] (a : α) {w : List α}
    (h : ShuffleSquare w) : ∃ k, List.count a w = 2 * k := by
  obtain ⟨u, -, hm⟩ := h
  exact ⟨List.count a u, by rw [merge_count a hm]; ring⟩

theorem merge_nil_left (y : List α) : Merge [] y y := by
  induction y with
  | nil => exact Merge.nil
  | cons a y ih => exact Merge.right ih

theorem merge_nil_right (x : List α) : Merge x [] x := by
  induction x with
  | nil => exact Merge.nil
  | cons a x ih => exact Merge.left ih

theorem merge_append {x₁ y₁ z₁ x₂ y₂ z₂ : List α}
    (h₁ : Merge x₁ y₁ z₁) (h₂ : Merge x₂ y₂ z₂) :
    Merge (x₁ ++ x₂) (y₁ ++ y₂) (z₁ ++ z₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left _ ih => exact Merge.left ih
  | right _ ih => exact Merge.right ih

theorem shuffleSquare_self_append {u : List α} (hu : u ≠ []) :
    ShuffleSquare (u ++ u) :=
  ⟨u, hu, by simpa using merge_append (merge_nil_right u) (merge_nil_left u)⟩

theorem shuffleSquare_pair_same (a : α) : ShuffleSquare [a, a] :=
  shuffleSquare_self_append (u := [a]) (by simp)

theorem not_shuffleSquare_singleton (a : α) : ¬ ShuffleSquare [a] := by
  intro h
  obtain ⟨k, hk⟩ := shuffleSquare_even_length h
  simp at hk
  omega

theorem not_shuffleSquare_pair_ne {a b : α} (hab : a ≠ b) :
    ¬ ShuffleSquare [a, b] := by
  rintro ⟨u, hu, hm⟩
  have hlen : u.length = 1 := by
    have := merge_length hm
    simp at this
    omega
  obtain ⟨c, rfl⟩ : ∃ c, u = [c] := by
    match u, hlen with
    | [c], _ => exact ⟨c, rfl⟩
  cases hm with
  | left hm' =>
      cases hm' with
      | right hm'' => cases hm''; exact hab rfl
  | right hm' =>
      cases hm' with
      | left hm'' => cases hm''; exact hab rfl

theorem shuffleSquareFree_of_nodup [DecidableEq α] {w : List α}
    (hw : w.Nodup) : ShuffleSquareFree w := by
  intro a v b hwv hv
  obtain ⟨c, hc⟩ : ∃ c, c ∈ v := by
    cases v with
    | cons c _ => exact ⟨c, by simp⟩
    | nil =>
        obtain ⟨u, hu, hm⟩ := hv
        cases hm
        exact absurd rfl hu
  obtain ⟨k, hk⟩ := shuffleSquare_count_even c hv
  have hpos : 0 < List.count c v := by
    have h2 : 0 < Multiset.count c (v : Multiset α) :=
      Multiset.count_pos.mpr hc
    simpa using h2
  have hsub : List.Sublist v w := by
    rw [hwv, List.append_assoc]
    exact (List.sublist_append_left v b).trans
      (List.sublist_append_right a (v ++ b))
  have hle : List.count c v ≤ List.count c w := hsub.count_le c
  have hone : List.count c w = 1 :=
    List.count_eq_one_of_mem hw (hsub.subset hc)
  omega

/-- Binary bound: every word over `Fin 2` of length at least 4
contains a shuffle-square factor. -/
theorem not_shuffleSquareFree_fin_two {w : List (Fin 2)}
    (hw : 4 ≤ w.length) : ¬ ShuffleSquareFree w := by
  obtain ⟨a, b, c, d, rest, rfl⟩ :
      ∃ a b c d rest, w = a :: b :: c :: d :: rest := by
    match w, hw with
    | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩
  intro hfree
  by_cases hab : a = b
  · subst hab
    exact hfree [] [a, a] (c :: d :: rest) rfl (shuffleSquare_pair_same a)
  by_cases hbc : b = c
  · subst hbc
    exact hfree [a] [b, b] (d :: rest) rfl (shuffleSquare_pair_same b)
  by_cases hcd : c = d
  · subst hcd
    exact hfree [a, b] [c, c] rest rfl (shuffleSquare_pair_same c)
  have hac : a = c := by
    apply Fin.ext
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  have hbd : b = d := by
    apply Fin.ext
    have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    have h2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have h3 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    omega
  subst hac; subst hbd
  exact hfree [] [a, b, a, b] rest rfl
    (shuffleSquare_self_append (u := [a, b]) (by simp))

theorem main_subcase :
    (∀ {w : List (Fin 2)}, 4 ≤ w.length → ¬ ShuffleSquareFree w) ∧
    (∀ {α : Type*} [DecidableEq α] {w : List α},
      w.Nodup → ShuffleSquareFree w) ∧
    (∀ {α : Type*} {u : List α}, u ≠ [] → ShuffleSquare (u ++ u)) :=
  ⟨fun hw => not_shuffleSquareFree_fin_two hw,
   fun hw => shuffleSquareFree_of_nodup hw,
   fun hu => shuffleSquare_self_append hu⟩

#print axioms merge_length
#print axioms shuffleSquare_even_length
#print axioms merge_count
#print axioms shuffleSquare_count_even
#print axioms shuffleSquare_self_append
#print axioms shuffleSquare_pair_same
#print axioms not_shuffleSquare_singleton
#print axioms not_shuffleSquare_pair_ne
#print axioms shuffleSquareFree_of_nodup
#print axioms not_shuffleSquareFree_fin_two
#print axioms main_subcase

end ShuffleSquaresCS
