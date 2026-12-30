import Mathlib.Tactic

/-!
# Reset words in NC — subcases

Stated problem: can a reset (synchronizing) word for a synchronizing
automaton be found in NC (parallel polylogarithmic time)?  This file
uses its own explicit definitions and is **not** claimed as a proof of
the posed target: no parallel algorithm and no lower bound is given.

What is proved is the elementary landscape, including the pair-merging
criterion in quantitative form: if every pair of states can be merged
by a word of length at most `L`, then a reset word of length at most
`(n - 1) * L` exists, by repeatedly shrinking the current image set.
Reset words persist under appending or prepending arbitrary letters,
a constant letter resets in one step, no reset word exists when every
letter acts bijectively on at least two states, and a shortest reset
word exists whenever any reset word does.

Genuine attempt (side probes, not formalised, reset105_search.py):
shortest reset words were computed by subset BFS.  Random binary
automata were synchronizing in 233/300 to 291/300 of cases for
`n = 4` to `12`, with mean shortest lengths 2.85 to 7.72 against the
Černý bound `(n-1)^2`, which the Černý automaton attained exactly for
`n = 3` to `12`.  Exhaustively at `n = 4`, 51520 of 65536 binary
automata synchronize, with maximum shortest length 9.  Greedy
subset-shrinking (always apply a letter minimising the image) stalled
on most synchronizing instances — it succeeded only 133/233 down to
39/286 of the time — so that naive parallelisable rule does not find
reset words.  Maximum pair-merging distances in random synchronizing
automata averaged 4.54, 5.38 and 5.88 at `n = 8, 12, 16`.  No NC
algorithm and no lower bound was found.

Disclosure: the all-of-GitHub exact search returned one open upstream
review issue whose title contains the exact problem identifier and a
short sketch fragment; the title was seen, no body was read, and
nothing from it was used or copied.  All-GitHub exact identifier,
exact title and repository searches returned 0, and code search
returned 10 hits by path only with no `proofs/` path: crowded at
review level upstream, no exact-identifier proof path.
-/

namespace ResetWord

variable {Q σ : Type*} [DecidableEq Q]

/-- Action of a word, read left to right. -/
def act (δ : σ → Q → Q) : List σ → Q → Q
  | [], q => q
  | a :: w, q => act δ w (δ a q)

omit [DecidableEq Q] in
theorem act_nil (δ : σ → Q → Q) (q : Q) : act δ [] q = q := rfl

omit [DecidableEq Q] in
theorem act_cons (δ : σ → Q → Q) (a : σ) (w : List σ) (q : Q) :
    act δ (a :: w) q = act δ w (δ a q) := rfl

omit [DecidableEq Q] in
theorem act_append (δ : σ → Q → Q) (u v : List σ) (q : Q) :
    act δ (u ++ v) q = act δ v (act δ u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (q := δ a q)

/-- A word resets the automaton if it sends every state to one state. -/
def Resets (δ : σ → Q → Q) (w : List σ) : Prop :=
  ∀ q r : Q, act δ w q = act δ w r

omit [DecidableEq Q] in
theorem resets_append_right {δ : σ → Q → Q} {w : List σ} (h : Resets δ w)
    (v : List σ) : Resets δ (w ++ v) := by
  intro q r
  rw [act_append, act_append, h q r]

omit [DecidableEq Q] in
theorem resets_append_left {δ : σ → Q → Q} {w : List σ} (h : Resets δ w)
    (v : List σ) : Resets δ (v ++ w) := by
  intro q r
  rw [act_append, act_append]
  exact h _ _

omit [DecidableEq Q] in
theorem resets_of_constant {δ : σ → Q → Q} {a : σ} {c : Q}
    (h : ∀ q, δ a q = c) : Resets δ [a] := by
  intro q r
  show act δ [] (δ a q) = act δ [] (δ a r)
  rw [h q, h r]

omit [DecidableEq Q] in
theorem act_bijective {δ : σ → Q → Q} (h : ∀ a, Function.Bijective (δ a))
    (w : List σ) : Function.Bijective (act δ w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons a w ih =>
      have : act δ (a :: w) = act δ w ∘ δ a := rfl
      rw [this]
      exact ih.comp (h a)

omit [DecidableEq Q] in
theorem not_resets_of_bijective {δ : σ → Q → Q} (h : ∀ a, Function.Bijective (δ a))
    {q r : Q} (hqr : q ≠ r) (w : List σ) : ¬ Resets δ w := by
  intro hw
  exact hqr ((act_bijective h w).injective (hw q r))

/-- The image of a set of states under a word never grows. -/
theorem image_card_le (δ : σ → Q → Q) (w : List σ) (S : Finset Q) :
    (S.image (act δ w)).card ≤ S.card :=
  Finset.card_image_le

theorem image_mono (δ : σ → Q → Q) (w : List σ) {S T : Finset Q} (h : S ⊆ T) :
    S.image (act δ w) ⊆ T.image (act δ w) :=
  Finset.image_subset_image h

theorem image_append (δ : σ → Q → Q) (u v : List σ) (S : Finset Q) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨act δ u q, ⟨q, hq, rfl⟩, by rw [act_append]⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by rw [act_append]⟩

/-- Merging two distinct states strictly shrinks the image. -/
theorem image_card_lt_of_merge {δ : σ → Q → Q} {S : Finset Q} {q r : Q}
    (hq : q ∈ S) (hr : r ∈ S) (hqr : q ≠ r) {u : List σ}
    (hmerge : act δ u q = act δ u r) :
    (S.image (act δ u)).card < S.card := by
  have himg : S.image (act δ u) = (S.erase r).image (act δ u) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyr : y = r
      · exact ⟨q, ⟨hqr, hq⟩, by rw [hyr]; exact hmerge⟩
      · exact ⟨y, ⟨hyr, hy⟩, rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  calc (S.image (act δ u)).card = ((S.erase r).image (act δ u)).card := by rw [himg]
    _ ≤ (S.erase r).card := Finset.card_image_le
    _ < S.card := Finset.card_erase_lt_of_mem hr

/-- Quantitative pair-merging criterion: if every pair of states merges
by a word of length at most `L`, some word of length at most
`(|S| - 1) * L` collapses `S` to a single state. -/
theorem exists_collapse_length_le {δ : σ → Q → Q} {L : ℕ}
    (hpair : ∀ q r : Q, ∃ u : List σ, u.length ≤ L ∧ act δ u q = act δ u r) :
    ∀ (k : ℕ) (S : Finset Q), S.card = k → S.Nonempty →
      ∃ w : List σ, (S.image (act δ w)).card = 1 ∧ w.length ≤ (S.card - 1) * L := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro S hcard hne
      by_cases h1 : S.card ≤ 1
      · refine ⟨[], ?_, by simp⟩
        have himg : (S.image (act δ [])).card = S.card := by
          simp [act]
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      · have h1 : 1 < S.card := Nat.lt_of_not_ge h1
        obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp h1
        obtain ⟨u, hu_len, hu_merge⟩ := hpair q r
        set S' := S.image (act δ u) with hS'
        have hlt : S'.card < S.card :=
          image_card_lt_of_merge hq hr hqr hu_merge
        have hne' : S'.Nonempty := by
          obtain ⟨x, hx⟩ := hne
          exact ⟨act δ u x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
        obtain ⟨v, hv_card, hv_len⟩ := ih S'.card (by omega) S' rfl hne'
        refine ⟨u ++ v, ?_, ?_⟩
        · rw [image_append]
          exact hv_card
        · rw [List.length_append]
          have hpos' : 0 < S'.card := Finset.card_pos.mpr hne'
          calc u.length + v.length ≤ L + (S'.card - 1) * L :=
                Nat.add_le_add hu_len hv_len
            _ = (S'.card - 1 + 1) * L := by ring
            _ ≤ (S.card - 1) * L :=
                Nat.mul_le_mul_right L (by omega)

/-- Pair-merging criterion: a finite nonempty automaton in which every
pair of states can be merged has a reset word. -/
theorem exists_resets_of_pair_merge [Fintype Q] [Nonempty Q] {δ : σ → Q → Q}
    (hpair : ∀ q r : Q, ∃ u : List σ, act δ u q = act δ u r) :
    ∃ w : List σ, Resets δ w := by
  classical
  -- Bound all finitely many pair-merging words by one length.
  choose u hu using hpair
  obtain ⟨L, hL⟩ : ∃ L, ∀ q r, (u q r).length ≤ L := by
    refine ⟨∑ q, ∑ r, (u q r).length, fun q r => ?_⟩
    calc (u q r).length ≤ ∑ r', (u q r').length :=
          Finset.single_le_sum (f := fun r' => (u q r').length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      _ ≤ ∑ q', ∑ r', (u q' r').length :=
          Finset.single_le_sum (f := fun q' => ∑ r', (u q' r').length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  obtain ⟨w, hw_card, -⟩ :=
    exists_collapse_length_le (δ := δ) (L := L)
      (fun q r => ⟨u q r, hL q r, hu q r⟩)
      (Finset.univ.card) Finset.univ rfl Finset.univ_nonempty
  refine ⟨w, fun q r => ?_⟩
  have hq : act δ w q ∈ Finset.univ.image (act δ w) :=
    Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  have hr : act δ w r ∈ Finset.univ.image (act δ w) :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hw_card
  rw [hx] at hq hr
  simp only [Finset.mem_singleton] at hq hr
  rw [hq, hr]

omit [DecidableEq Q] in
/-- A shortest reset word exists whenever a reset word does. -/
theorem exists_shortest_resets {δ : σ → Q → Q} {w : List σ} (h : Resets δ w) :
    ∃ v : List σ, Resets δ v ∧ ∀ u : List σ, Resets δ u → v.length ≤ u.length := by
  classical
  have hex : ∃ n, ∃ v : List σ, Resets δ v ∧ v.length = n :=
    ⟨w.length, w, h, rfl⟩
  obtain ⟨v, hv, hv_len⟩ := Nat.find_spec hex
  refine ⟨v, hv, fun u hu => ?_⟩
  rw [hv_len]
  exact Nat.find_min' hex ⟨u, hu, rfl⟩

theorem main_subcase [Fintype Q] [Nonempty Q] {δ : σ → Q → Q} {L : ℕ}
    (hpair : ∀ q r : Q, ∃ u : List σ, u.length ≤ L ∧ act δ u q = act δ u r) :
    ∃ w : List σ, Resets δ w ∧ w.length ≤ (Fintype.card Q - 1) * L := by
  obtain ⟨w, hw_card, hw_len⟩ :=
    exists_collapse_length_le (δ := δ) (L := L) hpair
      (Finset.univ.card) Finset.univ rfl Finset.univ_nonempty
  refine ⟨w, fun q r => ?_, by simpa using hw_len⟩
  have hq : act δ w q ∈ Finset.univ.image (act δ w) :=
    Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  have hr : act δ w r ∈ Finset.univ.image (act δ w) :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hw_card
  rw [hx] at hq hr
  simp only [Finset.mem_singleton] at hq hr
  rw [hq, hr]

#print axioms act_append
#print axioms resets_append_right
#print axioms resets_append_left
#print axioms resets_of_constant
#print axioms not_resets_of_bijective
#print axioms image_card_le
#print axioms image_card_lt_of_merge
#print axioms exists_collapse_length_le
#print axioms exists_resets_of_pair_merge
#print axioms exists_shortest_resets
#print axioms main_subcase

end ResetWord
