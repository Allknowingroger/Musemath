import Mathlib.Tactic

/-!
# nonchalant-words-three-letters — subcases (explicitly non-progress)

The nonchalant (greedy) word over a three-letter alphabet starts
with the first letter and repeatedly inserts the earliest possible
letter at the rightmost possible position so that the word stays
square-free (no factor `XX` with `X` nonempty).  Whether this
procedure ever gets stuck is the posed target.

The upstream definitions were not in the extracted statement
(the extracted statement contained a placeholder skeleton, which
was withheld), so this file uses its own explicit definitions
below and is **not** claimed as a proof of the posed target.
The never-stuck question itself is untouched.

Genuine attempt (side probe, not formalised; see the evidence
README): simulating the greedy procedure reached length 2001
without getting stuck, with insertion suffix lengths at most 15
(1892 appends out of 2000 steps).

Proved here, explicitly non-progress:
* inserting a letter absent from a square-free word, at any
  position, keeps it square-free (`squareFree_insert_absent`);
* hence a square-free word over `Fin 3` missing a letter can
  always be extended (`extendable_of_missing`); a word at which
  the greedy procedure is stuck must use every letter;
* a square-free word over `Fin 2` has length at most 3
  (`length_le_three_of_squareFree_fin_two`);
* the eighth greedy word `12131231` is square-free
  (`greedy_eight_squareFree`).
-/

namespace NonchalantCS


/-- A word is square-free when every two consecutive blocks of
equal positive length differ somewhere. -/
def SquareFree {α : Type*} (w : List α) : Prop :=
  ∀ i ∈ List.range w.length, ∀ L ∈ List.range (w.length + 1),
    0 < L → i + 2 * L ≤ w.length →
    ∃ j ∈ List.range L, w[i + j]? ≠ w[i + L + j]?

private theorem get_insert_lt {α : Type*} {a b : List α} {c : α} {q : ℕ}
    (hq : q < a.length) :
    (a ++ c :: b)[q]? = (a ++ b)[q]? := by
  simp [List.getElem?_append, hq]

private theorem get_insert_gt {α : Type*} {a b : List α} {c : α} {q : ℕ}
    (hq : a.length < q) :
    (a ++ c :: b)[q]? = (a ++ b)[q - 1]? := by
  simp [List.getElem?_append, show ¬ q < a.length by omega,
    show ¬ q - 1 < a.length by omega]
  cases hq' : q - a.length with
  | zero => omega
  | succ n =>
    simp only [List.getElem?_cons_succ]
    have : n = q - 1 - a.length := by omega
    rw [this]

private theorem get_insert_eq {α : Type*} {a b : List α} {c : α} :
    (a ++ c :: b)[a.length]? = some c := by
  simp

private theorem get_insert_ne {α : Type*} {a b : List α} {c : α} {q : ℕ}
    (hc : c ∉ a ++ b) (_hq : q < a.length + 1 + b.length)
    (hne : q ≠ a.length) :
    (a ++ c :: b)[q]? ≠ some c := by
  intro hEq
  apply hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [get_insert_lt hlt] at hEq
    exact List.mem_of_getElem? hEq
  · rw [get_insert_gt hgt] at hEq
    exact List.mem_of_getElem? hEq

/-- Inserting a letter that does not occur in a square-free word,
at any position, keeps the word square-free. -/
theorem squareFree_insert_absent {α : Type*} {a b : List α} {c : α}
    (hc : c ∉ a ++ b) (h : SquareFree (a ++ b)) :
    SquareFree (a ++ c :: b) := by
  intro i hi L hL hpos hbound
  simp only [List.mem_range, List.length_append, List.length_cons] at hi hL
  simp only [List.length_append, List.length_cons] at hbound
  by_cases hbefore : i + 2 * L ≤ a.length
  · obtain ⟨j, hj, hne⟩ := h i (by simp; omega) L (by simp; omega) hpos
      (by simp; omega)
    refine ⟨j, hj, ?_⟩
    simp only [List.mem_range] at hj
    rw [get_insert_lt (by omega), get_insert_lt (by omega)]
    exact hne
  by_cases hafter : a.length < i
  · obtain ⟨j, hj, hne⟩ := h (i - 1) (by simp; omega) L (by simp; omega) hpos
      (by simp; omega)
    refine ⟨j, hj, ?_⟩
    simp only [List.mem_range] at hj
    rw [get_insert_gt (by omega), get_insert_gt (by omega)]
    convert hne using 2 <;> omega
  by_cases hfirst : i ≤ a.length ∧ a.length < i + L
  · refine ⟨a.length - i, by simp; omega, ?_⟩
    have h1 : (a ++ c :: b)[i + (a.length - i)]? = some c := by
      have e : i + (a.length - i) = a.length := by omega
      rw [e]; exact get_insert_eq
    rw [h1]
    exact Ne.symm (get_insert_ne hc (by omega) (by omega))
  · have hsecond : i + L ≤ a.length ∧ a.length < i + 2 * L := by
      constructor <;> omega
    refine ⟨a.length - (i + L), by simp; omega, ?_⟩
    have h2 : (a ++ c :: b)[i + L + (a.length - (i + L))]? = some c := by
      have e : i + L + (a.length - (i + L)) = a.length := by omega
      rw [e]; exact get_insert_eq
    rw [h2]
    exact get_insert_ne hc (by omega) (by omega)

/-- A square-free word over `Fin 3` missing a letter can always be
extended by inserting that letter (at the end, say), so a word at
which the greedy procedure is stuck must use every letter. -/
theorem extendable_of_missing {w : List (Fin 3)} {c : Fin 3}
    (hc : c ∉ w) (h : SquareFree w) :
    SquareFree (w ++ [c]) := by
  have := squareFree_insert_absent (a := w) (b := []) (c := c)
    (by simpa using hc) (by simpa using h)
  simpa using this

/-- A square-free word over a two-letter alphabet has length at
most three: in any four letters, two consecutive pairs repeat. -/
theorem length_le_three_of_squareFree_fin_two {w : List (Fin 2)}
    (h : SquareFree w) : w.length ≤ 3 := by
  by_contra hlen
  push Not at hlen
  have key : ∀ i (hi : i < 3), w[i]? ≠ w[i + 1]? := by
    intro i hi
    obtain ⟨j, hj, hne⟩ := h i (by simp; omega) 1 (by simp; omega)
      (by omega) (by omega)
    simp only [List.mem_range] at hj
    interval_cases j
    simpa using hne
  have h01 := key 0 (by omega)
  have h12 := key 1 (by omega)
  have h23 := key 2 (by omega)
  have get_some : ∀ i (hi : i < w.length), ∃ x : Fin 2, w[i]? = some x :=
    fun i hi => ⟨w[i], List.getElem?_eq_getElem hi⟩
  obtain ⟨x0, hx0⟩ := get_some 0 (by omega)
  obtain ⟨x1, hx1⟩ := get_some 1 (by omega)
  obtain ⟨x2, hx2⟩ := get_some 2 (by omega)
  obtain ⟨x3, hx3⟩ := get_some 3 (by omega)
  rw [hx0, hx1] at h01
  rw [hx1, hx2] at h12
  rw [hx2, hx3] at h23
  simp only [ne_eq, Option.some.injEq] at h01 h12 h23
  have e02 : x0 = x2 := by
    have a := x0.isLt; have b := x1.isLt; have c := x2.isLt
    have h01' : x0.val ≠ x1.val := fun he => h01 (Fin.ext he)
    have h12' : x1.val ≠ x2.val := fun he => h12 (Fin.ext he)
    apply Fin.ext; omega
  have e13 : x1 = x3 := by
    have a := x1.isLt; have b := x2.isLt; have c := x3.isLt
    have h12' : x1.val ≠ x2.val := fun he => h12 (Fin.ext he)
    have h23' : x2.val ≠ x3.val := fun he => h23 (Fin.ext he)
    apply Fin.ext; omega
  obtain ⟨j, hj, hne⟩ := h 0 (by simp; omega) 2 (by simp; omega)
    (by omega) (by omega)
  simp only [List.mem_range] at hj
  interval_cases j
  · simp only [zero_add] at hne
    rw [hx0, hx2] at hne
    exact hne (by rw [e02])
  · rw [hx1, hx3] at hne
    exact hne (by rw [e13])

/-- The eighth greedy word `12131231` (letters `0,1,2` for
`1,2,3`) is square-free. -/
theorem greedy_eight_squareFree :
    SquareFree ([0, 1, 0, 2, 0, 1, 2, 0] : List (Fin 3)) := by
  unfold SquareFree
  decide +kernel

#print axioms squareFree_insert_absent
#print axioms extendable_of_missing
#print axioms length_le_three_of_squareFree_fin_two
#print axioms greedy_eight_squareFree

end NonchalantCS
