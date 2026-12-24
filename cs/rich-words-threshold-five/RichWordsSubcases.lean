import Mathlib.Tactic

/-!
# rich-words-threshold-five — subcases (explicitly non-progress)

Stated problem: how little repetition is possible in a
palindrome-rich word on five letters?  A word is *rich* when it
has the maximum possible number of distinct palindromic factors,
`length + 1` including the empty word.  The repetition
threshold for rich words over a five-letter alphabet is the
posed target.

The upstream definitions were not in the extracted statement
(the extracted statement contained a placeholder skeleton, which
was withheld), so this file uses its own explicit definitions
below and is **not** claimed as a proof of the posed target.
The threshold question itself is untouched.

Genuine attempt (side probes, not formalised; see the evidence
README): rich-extension search (a letter extends a rich word
richly exactly when the longest palindromic suffix of the
extension is unioccurrent, checked with Manacher radii) found
rich words of length 200 over five letters with every factor
exponent at most 2, and length 300 with exponent at most 2.5.
Exhaustive canonical-renaming depth-first search over rich
square-free words (exponent `< 2`) on five letters terminated:
2130 nodes, maximum length 33.  So exponent 2 is a sharp
dividing line in these searches, but no infinite family or
threshold proof was found.

Proved subcases, explicitly non-progress:
* a word of length `n` has at most `n + 1` distinct
  palindromic factors, so the defect is nonnegative and
  vanishes exactly for rich words;
* richness is preserved by reversal;
* the empty word and every one-letter word are rich;
* a rich extension of a rich word creates exactly one new
  distinct palindromic factor;
* an explicit rich square-free word of length 21 over
  five letters.
-/

namespace RichWordsCS

variable {α : Type*} [DecidableEq α]

/-- All factors (contiguous blocks) of a word, as a finset. -/
def factors (w : List α) : Finset (List α) :=
  (w.tails.flatMap List.inits).toFinset

/-- Distinct palindromic factors of a word, including `[]`. -/
def palFactors (w : List α) : Finset (List α) :=
  (factors w).filter (fun u => u.reverse = u)

/-- A word is rich when it has `length + 1` distinct
palindromic factors. -/
def IsRich (w : List α) : Prop :=
  (palFactors w).card = w.length + 1

/-- The defect: how far a word is from rich. -/
def defect (w : List α) : ℕ :=
  w.length + 1 - (palFactors w).card

theorem mem_factors_iff {u w : List α} :
    u ∈ factors w ↔ u <:+: w := by
  constructor
  · intro hu
    simp only [factors, List.mem_toFinset, List.mem_flatMap] at hu
    obtain ⟨t, ht, hu⟩ := hu
    rw [List.mem_tails] at ht
    rw [List.mem_inits] at hu
    obtain ⟨x, hx⟩ := ht
    obtain ⟨y, hy⟩ := hu
    exact ⟨x, y, by rw [List.append_assoc, hy, hx]⟩
  · rintro ⟨x, y, rfl⟩
    simp only [factors, List.mem_toFinset, List.mem_flatMap]
    exact ⟨u ++ y, by
      rw [List.mem_tails]
      exact ⟨x, by rw [List.append_assoc]⟩, by
      rw [List.mem_inits]
      exact ⟨y, rfl⟩⟩

theorem mem_palFactors_iff {u w : List α} :
    u ∈ palFactors w ↔ u <:+: w ∧ u.reverse = u := by
  simp [palFactors, mem_factors_iff]

theorem palFactors_mono_append (w : List α) (a : α) :
    palFactors w ⊆ palFactors (w ++ [a]) := by
  intro u hu
  rw [mem_palFactors_iff] at hu ⊢
  obtain ⟨⟨x, y, rfl⟩, hpal⟩ := hu
  exact ⟨⟨x, y ++ [a], by simp [List.append_assoc]⟩, hpal⟩

omit [DecidableEq α] in
/-- A factor of `w ++ [a]` that is not a factor of `w` is a
suffix of `w ++ [a]`. -/
theorem suffix_of_infix_append_singleton {u w : List α} {a : α}
    (hu : u <:+: w ++ [a]) (hnot : ¬ u <:+: w) :
    u <:+ w ++ [a] := by
  obtain ⟨x, y, hxy⟩ := hu
  cases y with
  | nil => exact ⟨x, by simpa using hxy⟩
  | cons b y =>
    exfalso
    apply hnot
    refine ⟨x, (b :: y).dropLast, ?_⟩
    have h := congrArg List.dropLast hxy
    simp only [List.dropLast_append_of_ne_nil (by simp : (b :: y) ≠ []),
      List.dropLast_append_of_ne_nil (by simp : ([a] : List α) ≠ [])] at h
    simpa [List.append_assoc] using h

omit [DecidableEq α] in
/-- A palindromic suffix of a palindrome is also a prefix. -/
theorem prefix_of_suffix_palindrome {u s : List α}
    (hu : u.reverse = u) (hs : s.reverse = s) (h : u <:+ s) :
    u <+: s := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t.reverse, ?_⟩
  have hrev : s.reverse = u.reverse ++ t.reverse := by
    rw [← ht, List.reverse_append]
  rw [hs, hu] at hrev
  exact hrev.symm

/-- Every word has a longest palindromic suffix. -/
theorem exists_longest_pal_suffix (w : List α) :
    ∃ s, s <:+ w ∧ s.reverse = s ∧
      ∀ u, u <:+ w → u.reverse = u → u.length ≤ s.length := by
  classical
  set S := w.tails.toFinset.filter (fun u => u.reverse = u) with hS
  have hne : S.Nonempty := by
    refine ⟨[], ?_⟩
    simp [hS, List.mem_tails]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S List.length hne
  simp only [hS, Finset.mem_filter, List.mem_toFinset, List.mem_tails] at hs
  refine ⟨s, hs.1, hs.2, fun u hu hupal => hmax u ?_⟩
  simp only [hS, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
  exact ⟨hu, hupal⟩

/-- Appending one letter creates at most one new distinct
palindromic factor: the longest palindromic suffix. -/
theorem palFactors_append_subset_insert (w : List α) (a : α) :
    ∃ s, palFactors (w ++ [a]) ⊆ insert s (palFactors w) := by
  obtain ⟨s, hs_suf, hs_pal, hs_max⟩ :=
    exists_longest_pal_suffix (w ++ [a])
  refine ⟨s, fun u hu => ?_⟩
  rw [mem_palFactors_iff] at hu
  by_cases huw : u <:+: w
  · exact Finset.mem_insert_of_mem (mem_palFactors_iff.mpr ⟨huw, hu.2⟩)
  · have hu_suf := suffix_of_infix_append_singleton hu.1 huw
    by_cases hus : u = s
    · rw [hus]; exact Finset.mem_insert_self s _
    · exfalso
      apply huw
      have hlen : u.length < s.length := by
        rcases lt_or_eq_of_le (hs_max u hu_suf hu.2) with h | h
        · exact h
        · exfalso
          apply hus
          obtain ⟨x, hx⟩ := hu_suf
          obtain ⟨y, hy⟩ := hs_suf
          exact (List.append_inj' (hx.trans hy.symm) h).2
      -- `u` is a proper palindromic suffix of the longest
      -- palindromic suffix `s`, hence a prefix of `s`, hence a
      -- factor of `w`.
      obtain ⟨t, ht⟩ := prefix_of_suffix_palindrome hu.2 hs_pal
        (List.suffix_of_suffix_length_le hu_suf hs_suf hlen.le)
      have ht_ne : t ≠ [] := by
        rintro rfl
        simp at ht
        exact hus ht
      obtain ⟨x, hx⟩ := hs_suf
      refine ⟨x, t.dropLast, ?_⟩
      have hs_ne : s ≠ [] := by
        rintro rfl
        simp at ht
        exact ht_ne ht.2
      have hdrop := congrArg List.dropLast hx
      simp only [List.dropLast_append_of_ne_nil hs_ne,
        List.dropLast_append_of_ne_nil (by simp : ([a] : List α) ≠ []),
        List.dropLast_singleton, List.append_nil] at hdrop
      rw [← hdrop, ← ht, List.dropLast_append_of_ne_nil ht_ne,
        List.append_assoc]

theorem palFactors_nil : palFactors ([] : List α) = {[]} := by
  ext u
  simp only [mem_palFactors_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, y, hxy⟩, -⟩
    have hlen := congrArg List.length hxy
    simp only [List.length_append, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    exact ⟨⟨[], [], rfl⟩, rfl⟩

/-- A word of length `n` has at most `n + 1` distinct
palindromic factors. -/
theorem card_palFactors_le (w : List α) :
    (palFactors w).card ≤ w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [palFactors_nil]
  | append_singleton v a ih =>
    obtain ⟨s, hs⟩ := palFactors_append_subset_insert v a
    calc (palFactors (v ++ [a])).card
        ≤ (insert s (palFactors v)).card :=
          Finset.card_le_card hs
      _ ≤ (palFactors v).card + 1 := Finset.card_insert_le _ _
      _ ≤ v.length + 1 + 1 := by omega
      _ = (v ++ [a]).length + 1 := by simp

theorem defect_eq_zero_iff {w : List α} :
    defect w = 0 ↔ IsRich w := by
  have h := card_palFactors_le w
  simp only [defect, IsRich]
  omega

theorem palFactors_reverse (w : List α) :
    palFactors w.reverse = (palFactors w).image List.reverse := by
  ext u
  simp only [mem_palFactors_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hpal⟩
    refine ⟨u, ⟨⟨y.reverse, x.reverse, ?_⟩, hpal⟩, hpal⟩
    have h := congrArg List.reverse hxy
    simp only [List.reverse_append, List.reverse_reverse] at h
    rw [hpal] at h
    simpa [List.append_assoc] using h
  · rintro ⟨v, ⟨⟨x, y, hxy⟩, hvpal⟩, rfl⟩
    constructor
    · refine ⟨y.reverse, x.reverse, ?_⟩
      rw [← hxy]
      simp [List.reverse_append, List.append_assoc]
    · simp [hvpal]

theorem isRich_reverse {w : List α} (h : IsRich w) :
    IsRich w.reverse := by
  simp only [IsRich, palFactors_reverse, List.length_reverse] at h ⊢
  rw [Finset.card_image_of_injective _ List.reverse_injective]
  exact h

theorem isRich_nil : IsRich ([] : List α) := by
  simp [IsRich, palFactors_nil]

theorem isRich_singleton (a : α) : IsRich [a] := by
  have h : palFactors [a] = {[], [a]} := by
    ext u
    simp only [mem_palFactors_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, y, hxy⟩, hpal⟩
      have hlen := congrArg List.length hxy
      simp only [List.length_append, List.length_singleton] at hlen
      have hu_le : u.length ≤ 1 := by omega
      interval_cases hu : u.length
      · left
        exact List.eq_nil_of_length_eq_zero hu
      · right
        have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hx, hy] at hxy
        exact hxy
    · rintro (rfl | rfl)
      · exact ⟨⟨[], [a], rfl⟩, rfl⟩
      · exact ⟨⟨[], [], rfl⟩, rfl⟩
  simp [IsRich, h]

/-- A rich extension of a rich word creates exactly one new
distinct palindromic factor. -/
theorem existsUnique_new_palFactor {w : List α} {a : α}
    (hw : IsRich w) (hwa : IsRich (w ++ [a])) :
    ∃! u, u ∈ palFactors (w ++ [a]) ∧ u ∉ palFactors w := by
  obtain ⟨s, hs⟩ := palFactors_append_subset_insert w a
  have hs_new : s ∉ palFactors w := by
    intro hs_mem
    have hsub : palFactors (w ++ [a]) ⊆ palFactors w := by
      intro u hu
      rcases Finset.mem_insert.mp (hs hu) with rfl | h
      · exact hs_mem
      · exact h
    have hcard := Finset.card_le_card hsub
    simp only [IsRich, List.length_append, List.length_singleton] at hw hwa
    omega
  have hs_mem : s ∈ palFactors (w ++ [a]) := by
    by_contra hnot
    have hsub : palFactors (w ++ [a]) ⊆ palFactors w := by
      intro u hu
      rcases Finset.mem_insert.mp (hs hu) with rfl | h
      · exact absurd hu hnot
      · exact h
    have hcard := Finset.card_le_card hsub
    simp only [IsRich, List.length_append, List.length_singleton] at hw hwa
    omega
  refine ⟨s, ⟨hs_mem, hs_new⟩, fun u hu => ?_⟩
  rcases Finset.mem_insert.mp (hs hu.1) with h | h
  · exact h
  · exact absurd h hu.2

/-- An explicit rich word of length 21 over five letters,
a prefix of the longest rich square-free word found by the
exhaustive search described above. -/
def exampleWord : List (Fin 5) :=
  [0, 1, 0, 2, 3, 2, 0, 1, 0, 2, 0, 1, 4, 1, 0, 2, 0, 1, 0, 2, 3]

theorem exampleWord_isRich : IsRich exampleWord := by
  unfold IsRich
  decide +kernel

/-- The explicit word is square-free: no factor is a square
of a nonempty word. -/
theorem exampleWord_squareFree :
    ∀ u ∈ factors exampleWord, ∀ v : List (Fin 5),
      u = v ++ v → v = [] := by
  have hcheck : ∀ u ∈ factors exampleWord,
      ∀ v ∈ factors exampleWord, u = v ++ v → v = [] := by
    decide +kernel
  intro u hu v huv
  apply hcheck u hu v _ huv
  rw [mem_factors_iff] at hu ⊢
  obtain ⟨x, y, hxy⟩ := hu
  exact ⟨x, v ++ y, by rw [← hxy, huv]; simp [List.append_assoc]⟩

#print axioms card_palFactors_le
#print axioms defect_eq_zero_iff
#print axioms isRich_reverse
#print axioms isRich_singleton
#print axioms existsUnique_new_palFactor
#print axioms exampleWord_isRich
#print axioms exampleWord_squareFree

end RichWordsCS
