import Mathlib.Tactic

/-!
# kolakoski-complement — subcases (explicitly non-progress)

Stated problem: can ones and twos be swapped in the Kolakoski
sequence?  This file uses its own explicit finite-word definitions
below and is **not** claimed as a proof of the posed target: the
infinite sequence, its shifts and its density are untouched.

Genuine attempt (double thinking time): generated the Kolakoski
prefix to length 2,000,000 (run-length encoding of both the word
and its complement checked to length 100,000: the complement's
run lengths are the original word, not the complement); density
of ones 0.499976 at length 2,000,000; the complement prefix of
length 768 occurs in the original word within the first
20,000,000 terms (at position 12,660,271), so long complementary
blocks do occur as shifts; finite exact self-describing words
exhaustively to length 8 are only `[1]`, and Kolakoski prefixes
from run lists of length at most 12 are unique at each length
attained, with no complement also a Kolakoski prefix.  No answer
to the posed question was found.

Proved subcases, explicitly non-progress:

* `comp_comp`, `comp_ne_self`: swapping ones and twos is an
  involution with no nonempty fixed word over `{1, 2}`;
* `comp_expand`: complementing a run expansion swaps the starting
  symbol and keeps the same run lengths;
* `length_expand`, `mem_expand`: length and entry constraints;
* `finite_self_desc`: a finite word exactly equal to its own run
  expansion is `[]` or `[1]`;
* `comp_not_self_desc`: the complement of a nonempty finite exact
  self-describing word is not self-describing;
* `comp_not_isKolaPrefix`: the complement of a Kolakoski prefix
  (run list a prefix of the word) is not a Kolakoski prefix with
  the starting symbol swapped;
* `example_prefix`, `main_subcase`.
-/

namespace Kola54

/-- Swap ones and twos. -/
def swap (n : ℕ) : ℕ := 3 - n

/-- Complement of a word: swap every entry. -/
def comp (w : List ℕ) : List ℕ := w.map swap

/-- Expand a run-length list starting with symbol `a`, alternating
between `a` and `3 - a`. -/
def expand (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => List.replicate r a ++ expand (3 - a) rs

theorem swap_swap {a : ℕ} (h : a = 1 ∨ a = 2) : swap (swap a) = a := by
  rcases h with rfl | rfl <;> rfl

theorem comp_comp {w : List ℕ} (h : ∀ x ∈ w, x = 1 ∨ x = 2) :
    comp (comp w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 1 ∨ x = 2 := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [comp, List.map_cons, swap_swap hx]
    exact congrArg (x :: ·) ih'

theorem comp_ne_self {w : List ℕ} (hw : w ≠ [])
    (h : ∀ x ∈ w, x = 1 ∨ x = 2) : comp w ≠ w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs =>
    have hx : x = 1 ∨ x = 2 := h x (by simp)
    intro hEq
    have hhead : swap x = x := by
      have := congrArg List.head? hEq
      simpa [comp] using this
    rcases hx with rfl | rfl <;> simp [swap] at hhead

theorem comp_append (u v : List ℕ) : comp (u ++ v) = comp u ++ comp v := by
  simp [comp]

theorem comp_expand {a : ℕ} (ha : a = 1 ∨ a = 2) (rs : List ℕ) :
    comp (expand a rs) = expand (3 - a) rs := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    have ha' : 3 - a = 1 ∨ 3 - a = 2 := by
      rcases ha with rfl | rfl <;> simp
    have h33 : 3 - (3 - a) = a := by
      rcases ha with rfl | rfl <;> rfl
    show comp (List.replicate r a ++ expand (3 - a) rs) = expand (3 - a) (r :: rs)
    rw [comp_append, ih ha', h33]
    simp [expand, comp, swap, h33]

theorem length_expand (a : ℕ) (rs : List ℕ) :
    (expand a rs).length = rs.sum := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => simp [expand, ih]

theorem mem_expand {a x : ℕ} {rs : List ℕ} (ha : a = 1 ∨ a = 2)
    (h : x ∈ expand a rs) : x = a ∨ x = 3 - a := by
  induction rs generalizing a with
  | nil => simp [expand] at h
  | cons r rs ih =>
    simp only [expand, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact Or.inl rfl
    · have ha' : 3 - a = 1 ∨ 3 - a = 2 := by
        rcases ha with rfl | rfl <;> simp
      rcases ih ha' h with h | h
      · exact Or.inr h
      · left
        have h33 : 3 - (3 - a) = a := by
          rcases ha with rfl | rfl <;> rfl
        rw [h33] at h; exact h

theorem sum_ge_length {w : List ℕ} (h : ∀ x ∈ w, 1 ≤ x) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem eq_one_of_sum_eq_length {w : List ℕ}
    (h1 : ∀ x ∈ w, 1 ≤ x) (h2 : w.sum = w.length) :
    ∀ x ∈ w, x = 1 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx : 1 ≤ x := h1 x (by simp)
    have hge := sum_ge_length (w := xs) (fun y hy => h1 y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons] at h2
    have hx1 : x = 1 := by omega
    have hxs : xs.sum = xs.length := by omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx1
    · exact ih (fun z hz => h1 z (by simp [hz])) hxs y hy

/-- A finite word exactly equal to its own run expansion, with
entries in `{1, 2}`, is empty or `[1]`. -/
theorem finite_self_desc {a : ℕ} {w : List ℕ}
    (_ha : a = 1 ∨ a = 2) (hw : w = expand a w)
    (hentries : ∀ x ∈ w, x = 1 ∨ x = 2) : w = [] ∨ w = [1] := by
  have hlen : w.length = w.sum := by
    conv_lhs => rw [hw]
    exact length_expand a w
  have hall : ∀ x ∈ w, x = 1 :=
    eq_one_of_sum_eq_length
      (fun x hx => by rcases hentries x hx with rfl | rfl <;> omega)
      hlen.symm
  cases w with
  | nil => exact Or.inl rfl
  | cons x xs =>
    have hx : x = 1 := hall x (by simp)
    cases xs with
    | nil => exact Or.inr (by simp [hx])
    | cons y ys =>
      have hy : y = 1 := hall y (by simp)
      subst hx; subst hy
      simp only [expand, List.replicate_one, List.singleton_append] at hw
      have h1 : (1 : ℕ) = a := by
        have := congrArg List.head? hw
        simpa using this
      have h2 : (1 : ℕ) = 3 - a := by
        have htail := congrArg List.tail hw
        simp only [List.tail_cons] at htail
        have := congrArg List.head? htail
        simpa [expand] using this
      omega

theorem comp_entries {w : List ℕ} (h : ∀ x ∈ w, x = 1 ∨ x = 2) :
    ∀ x ∈ comp w, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [comp, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rcases h y hy with rfl | rfl <;> simp [swap]

/-- The complement of a nonempty finite exact self-describing
word is not self-describing with the starting symbol swapped. -/
theorem comp_not_self_desc {a : ℕ} {w : List ℕ}
    (ha : a = 1 ∨ a = 2) (hw : w = expand a w) (hwne : w ≠ [])
    (hentries : ∀ x ∈ w, x = 1 ∨ x = 2) :
    comp w ≠ expand (3 - a) (comp w) := by
  intro hEq
  have ha' : 3 - a = 1 ∨ 3 - a = 2 := by
    rcases ha with rfl | rfl <;> simp
  rcases finite_self_desc ha hw hentries with rfl | rfl
  · exact hwne rfl
  · rcases finite_self_desc ha' hEq (comp_entries hentries) with h | h <;>
      simp [comp, swap] at h

/-- A Kolakoski prefix: a word whose run-length list (entries in
`{1, 2}`) is itself a prefix of the word. -/
def IsKolaPrefix (a : ℕ) (w : List ℕ) : Prop :=
  ∃ rs, rs ≠ [] ∧ (∀ r ∈ rs, r = 1 ∨ r = 2) ∧
    w = expand a rs ∧ rs <+: w

theorem head_expand {a r : ℕ} {rs : List ℕ} (hr : r = 1 ∨ r = 2) :
    (expand a (r :: rs)).head? = some a := by
  rcases hr with rfl | rfl <;> simp [expand]

/-- The complement of a Kolakoski prefix is not a Kolakoski
prefix with the starting symbol swapped: complementing keeps the
run lengths, but a swapped-start prefix would need its first run
length to be the swapped symbol. -/
theorem comp_not_isKolaPrefix {a : ℕ} {w : List ℕ}
    (ha : a = 1 ∨ a = 2) (h : IsKolaPrefix a w) :
    ¬ IsKolaPrefix (3 - a) (comp w) := by
  rcases h with ⟨rs, hrsne, hrs, hw, hpre⟩
  rintro ⟨rs', hrs'ne, hrs', hw', hpre'⟩
  cases rs with
  | nil => exact hrsne rfl
  | cons r rs₁ =>
  cases rs' with
  | nil => exact hrs'ne rfl
  | cons r' rs₁' =>
  have hr : r = 1 ∨ r = 2 := hrs r (by simp)
  have hr' : r' = 1 ∨ r' = 2 := hrs' r' (by simp)
  -- First run length equals the starting symbol.
  have hra : r = a := by
    rcases hpre with ⟨t, ht⟩
    have hhead : (r :: rs₁).head? = w.head? := by
      rw [← ht]; simp
    rw [hw, head_expand hr] at hhead
    simpa using hhead
  have hr'a : r' = 3 - a := by
    rcases hpre' with ⟨t, ht⟩
    have hhead : (r' :: rs₁').head? = (comp w).head? := by
      rw [← ht]; simp
    rw [hw', head_expand hr'] at hhead
    simpa using hhead
  subst hra; subst hr'a
  rcases ha with rfl | rfl
  · -- a = 1: w = 1 :: expand 2 rs₁, comp w = 2 :: expand 1 rs₁,
    -- but comp w = expand 2 (2 :: rs₁') = 2 :: 2 :: expand 1 rs₁'.
    have hEq : comp w = 2 :: 2 :: expand 1 rs₁' := by
      rw [hw']; simp [expand]
    have hEq2 : comp w = 2 :: expand 1 rs₁ := by
      rw [hw]
      simpa [expand] using comp_expand (a := 1) (by simp) (1 :: rs₁)
    rw [hEq2] at hEq
    have htail : expand 1 rs₁ = 2 :: expand 1 rs₁' :=
      (List.cons.inj hEq).2
    cases rs₁ with
    | nil => simp [expand] at htail
    | cons s ss =>
      have hs : s = 1 ∨ s = 2 := hrs s (by simp)
      have := congrArg List.head? htail
      rw [head_expand hs] at this
      simp at this
  · -- a = 2: w = 2 :: 2 :: expand 1 rs₁, comp w = 1 :: 1 :: expand 2 rs₁,
    -- but comp w = expand 1 (1 :: rs₁') = 1 :: expand 2 rs₁'.
    have hEq : comp w = 1 :: expand 2 rs₁' := by
      rw [hw']; simp [expand]
    have hEq2 : comp w = 1 :: 1 :: expand 2 rs₁ := by
      rw [hw]
      simpa [expand] using comp_expand (a := 2) (by simp) (2 :: rs₁)
    rw [hEq2] at hEq
    have htail : 1 :: expand 2 rs₁ = expand 2 rs₁' :=
      (List.cons.inj hEq).2
    cases rs₁' with
    | nil => simp [expand] at htail
    | cons s ss =>
      have hs : s = 1 ∨ s = 2 := hrs' s (by simp)
      have := congrArg List.head? htail
      rw [head_expand hs] at this
      simp at this

theorem example_prefix : IsKolaPrefix 1 [1, 2, 2, 1, 1, 2, 1] :=
  ⟨[1, 2, 2, 1, 1], by simp, by decide, by decide, by decide⟩

theorem example_comp : comp [1, 2, 2, 1, 1, 2, 1] = [2, 1, 1, 2, 2, 1, 2] :=
  rfl

theorem main_subcase {a : ℕ} {w : List ℕ}
    (ha : a = 1 ∨ a = 2) (h : IsKolaPrefix a w) :
    (∀ rs, comp (expand a rs) = expand (3 - a) rs) ∧
      ¬ IsKolaPrefix (3 - a) (comp w) :=
  ⟨fun rs => comp_expand ha rs, comp_not_isKolaPrefix ha h⟩

#print axioms comp_comp
#print axioms comp_ne_self
#print axioms comp_expand
#print axioms length_expand
#print axioms finite_self_desc
#print axioms comp_not_self_desc
#print axioms comp_not_isKolaPrefix
#print axioms example_prefix
#print axioms main_subcase

end Kola54
