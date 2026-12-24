import Mathlib.Tactic

/-!
# extremal-square-free-four-letters — subcases (explicitly non-progress)

Stated problem: a word is square-free if it has no factor `xx`
with `x` nonempty.  Is it true that in every square-free word
over four letters one can insert a letter somewhere (also at
the ends) so that the word stays square-free?  Known true for
five or more letters, false for three letters; no exception on
four letters found up to length 1000 in a partial search.

This file uses its own explicit index-based definition of a
square factor below.  It is **not** claimed as a proof of the
posed target: words over four letters using all four letters,
of length at least two, are untouched in general.

Genuine attempt: annealing search for a counterexample (a
square-free word with zero valid insertions), minimising the
number of valid insertions over square-free words of lengths
8, 10, 12, 14, 16, 20, 32, 48 and 80.  Best valid-insertion
counts found were 12, 13, 14, 15, 16, 18, 28, 47 and 83
respectively — far from zero; no counterexample was found.

Proved subcases, explicitly non-progress:

* `squareFree_insert_absent`: inserting a letter that does not
  occur in the word, at any position, preserves square-freeness
  (any alphabet);
* `exists_insertion_of_missing`: hence a square-free word
  missing some letter can always be extended by insertion;
* `mem_of_no_insertion`: hence a counterexample over any
  alphabet must use every letter;
* `exists_insertion_fin4_of_length_le_one`: over four letters,
  every square-free word of length at most one admits a
  square-free insertion;
* `example_squareFree` / `example_validInsertionCount`: the
  explicit length-20 word found by the search is square-free
  and has exactly 18 valid insertions (of 84 possible).
-/

namespace ExtremalSquareFree

/-- A square factor, by indices: positions `i .. i+h-1` and
`i+h .. i+2h-1` agree, for some nonempty half-length `h`. -/
def HasSquare {α : Type*} (w : List α) : Prop :=
  ∃ i h : ℕ, 0 < h ∧ i + 2 * h ≤ w.length ∧
    ∀ j : ℕ, j < h → w[i + j]? = w[i + h + j]?

/-- Square-free means no square factor. -/
def SquareFree {α : Type*} (w : List α) : Prop := ¬ HasSquare w

/-- Boolean square-factor checker. -/
def hasSquareBool {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  (List.range w.length).any fun i =>
    (List.range (w.length / 2 + 1)).any fun h =>
      decide (0 < h ∧ i + 2 * h ≤ w.length) &&
        (List.range h).all fun j => decide (w[i + j]? = w[i + h + j]?)

theorem hasSquareBool_eq_true_iff {α : Type*} [DecidableEq α]
    (w : List α) : hasSquareBool w = true ↔ HasSquare w := by
  simp only [hasSquareBool, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨i, _, h, _, ⟨hh, hlen⟩, heq⟩
    exact ⟨i, h, hh, hlen, fun j hj => heq j hj⟩
  · rintro ⟨i, h, hh, hlen, heq⟩
    exact ⟨i, by omega, h, by omega, ⟨hh, hlen⟩, fun j hj => heq j hj⟩

theorem squareFree_iff_hasSquareBool {α : Type*} [DecidableEq α]
    (w : List α) : SquareFree w ↔ hasSquareBool w = false := by
  rw [SquareFree, ← hasSquareBool_eq_true_iff]
  cases hasSquareBool w <;> simp

/-- Inserting a letter absent from the word, anywhere,
preserves square-freeness. -/
theorem squareFree_insert_absent {α : Type*} {u v : List α} {c : α}
    (hc : c ∉ u ++ v) (hw : SquareFree (u ++ v)) :
    SquareFree (u ++ c :: v) := by
  intro hsq
  obtain ⟨i, h, hh, hlen, heq⟩ := hsq
  have hlen' : i + 2 * h ≤ u.length + 1 + v.length := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have get_lt : ∀ k : ℕ, k < u.length →
      (u ++ c :: v)[k]? = (u ++ v)[k]? := by
    intro k hk
    rw [List.getElem?_append_left hk, List.getElem?_append_left hk]
  have get_mid : (u ++ c :: v)[u.length]? = some c := by
    simp
  have get_gt : ∀ k : ℕ, u.length < k →
      (u ++ c :: v)[k]? = (u ++ v)[k - 1]? := by
    intro k hk
    rw [List.getElem?_append_right (by omega : u.length ≤ k),
      List.getElem?_append_right (by omega : u.length ≤ k - 1)]
    have hkk : k - u.length = (k - 1 - u.length) + 1 := by omega
    rw [hkk, List.getElem?_cons_succ]
  by_cases hblock : i + 2 * h ≤ u.length ∨ u.length < i
  · apply hw
    rcases hblock with hle | hlt
    · refine ⟨i, h, hh, by simp; omega, fun j hj => ?_⟩
      rw [← get_lt (i + j) (by omega), ← get_lt (i + h + j) (by omega)]
      exact heq j hj
    · refine ⟨i - 1, h, hh, by simp; omega, fun j hj => ?_⟩
      have e1 : i - 1 + j = (i + j) - 1 := by omega
      have e2 : i - 1 + h + j = (i + h + j) - 1 := by omega
      rw [e1, e2, ← get_gt (i + j) (by omega),
        ← get_gt (i + h + j) (by omega)]
      exact heq j hj
  · -- The square block contains the inserted position; the
    -- matching position in the other half then also carries
    -- `c`, contradicting absence.
    push Not at hblock
    obtain ⟨h1, h2⟩ := hblock
    by_cases hhalf : u.length < i + h
    · have hj : u.length - i < h := by omega
      have he := heq (u.length - i) hj
      have e1 : i + (u.length - i) = u.length := by omega
      have e2 : i + h + (u.length - i) = u.length + h := by omega
      rw [e1, e2, get_mid, get_gt (u.length + h) (by omega)] at he
      exact hc (List.mem_of_getElem? he.symm)
    · have hj : u.length - (i + h) < h := by omega
      have he := heq (u.length - (i + h)) hj
      have e1 : i + (u.length - (i + h)) = u.length - h := by omega
      have e2 : i + h + (u.length - (i + h)) = u.length := by omega
      rw [e1, e2, get_mid, get_lt (u.length - h) (by omega)] at he
      exact hc (List.mem_of_getElem? he)

/-- A square-free word missing some letter admits a
square-free insertion of that letter. -/
theorem exists_insertion_of_missing {α : Type*} {w : List α} {c : α}
    (hc : c ∉ w) (hw : SquareFree w) :
    ∃ u v : List α, w = u ++ v ∧ SquareFree (u ++ c :: v) := by
  refine ⟨[], w, rfl, ?_⟩
  simpa using squareFree_insert_absent (u := []) (v := w) hc hw

/-- A counterexample — a square-free word admitting no
square-free insertion — must use every letter. -/
theorem mem_of_no_insertion {α : Type*} {w : List α}
    (hw : SquareFree w)
    (h : ∀ (u v : List α) (c : α), w = u ++ v →
      ¬ SquareFree (u ++ c :: v)) (c : α) : c ∈ w := by
  by_contra hc
  exact h [] w c rfl (by
    simpa using squareFree_insert_absent (u := []) (v := w) hc hw)

/-- Over four letters, a square-free word of length at most
one admits a square-free insertion. -/
theorem exists_insertion_fin4_of_length_le_one {w : List (Fin 4)}
    (hw : SquareFree w) (hlen : w.length ≤ 1) :
    ∃ (u v : List (Fin 4)) (c : Fin 4),
      w = u ++ v ∧ SquareFree (u ++ c :: v) := by
  match w with
  | [] =>
    exact ⟨[], [], 0, rfl, by
      simpa using squareFree_insert_absent (u := []) (v := [])
        (c := (0 : Fin 4)) (by simp) hw⟩
  | [a] =>
    let c : Fin 4 := ⟨(a.val + 1) % 4, by omega⟩
    have hca : c ≠ a := by
      intro hcon
      have hv := congrArg Fin.val hcon
      simp only [c] at hv
      have ha : a.val < 4 := a.isLt
      omega
    refine ⟨[], [a], c, rfl, ?_⟩
    simpa using squareFree_insert_absent (u := []) (v := [a])
      (c := c) (by simp [hca]) hw
  | _ :: _ :: _ =>
    simp at hlen

/-- The explicit length-20 word from the annealing search. -/
def exampleWord : List ℕ :=
  [1, 3, 1, 0, 1, 3, 1, 2, 1, 0, 1, 2, 1, 3, 1, 2, 1, 0, 2, 0]

/-- Number of insertions (position, letter over `0..3`) that
keep the word square-free, by the boolean checker. -/
def validInsertionCount (w : List ℕ) : ℕ :=
  (((List.range (w.length + 1)).product (List.range 4)).filter
    fun p => !hasSquareBool (w.take p.1 ++ p.2 :: w.drop p.1)).length

theorem example_squareFree : SquareFree exampleWord := by
  rw [squareFree_iff_hasSquareBool]
  decide

theorem example_validInsertionCount :
    validInsertionCount exampleWord = 18 := by
  decide

#print axioms squareFree_insert_absent
#print axioms exists_insertion_of_missing
#print axioms mem_of_no_insertion
#print axioms exists_insertion_fin4_of_length_le_one
#print axioms example_squareFree
#print axioms example_validInsertionCount

end ExtremalSquareFree
