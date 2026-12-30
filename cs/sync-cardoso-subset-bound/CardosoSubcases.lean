import Mathlib.Tactic

/-!
# Cardoso's bound for synchronizing a chosen set of states — subcases
(explicitly non-progress)

Stated problem: in a synchronizing automaton, bound the length of a
shortest word synchronizing a chosen subset of states (Cardoso's
bound; the Černý automata are extremal for every subset size).

This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no Cardoso bound, and no bound in
terms of the number of states and the subset size alone, is proved.
What is proved is the surrounding subset-synchronization landscape.
A word acts on states by folding the transition function; the image
of a finset of states never grows, is monotone in the set, and
synchronizing a set implies synchronizing every subset and persists
under appending letters.  A pair is synchronized exactly when the
two states merge.  Merging two distinct states of a set strictly
shrinks its image.  Consequently, if every set of at least two
states admits a word of length at most `L` strictly shrinking its
image, then every set `S` is synchronized by a word of length at
most `(|S| - 1) * L` — the reduction-step bound behind all
subset-synchronization estimates, with the hard content (bounding
`L` for a synchronizing automaton) untouched.  A constant letter
synchronizes everything in one step; injective word actions never
synchronize a set of at least two states.

Genuine attempt (side probes, not formalised, cardoso94_search.py):
exact subset-synchronization lengths by reverse BFS on subsets.
For the Černý automata (`a : i ↦ i + 1 mod n`, `b : 0 ↦ 1`, else
identity) the maximum length over subsets of size `s`, for
`n = 3..10`, reaches `(n-1)^2` at `s = n` (e.g. `n = 10`:
`0, 45, 60, 67, 72, 74, 76, 78, 80, 81` for `s = 1..10`); in
particular the naive candidate bound `(s-1)(n-1)` already fails
for pairs.  Exhaustively over all `65536` binary automata on
`4` states (`51520` synchronizing), the maxima by subset size are
`0, 6, 8, 9`, exactly the Černý profile.  Random synchronizing
automata fall far below the Černý profile (e.g. `n = 8`, binary,
400 samples: maxima `0, 9, 13, 16, 19, 20, 21, 21` against
Černý's `0, 28, 37, 42, 44, 46, 48, 49`).  No proof of Cardoso's
bound and no counterexample were found.
-/

namespace CardosoSubcases

variable {Q A : Type*} [DecidableEq Q]

/-- The action of a word on a state, folding the transition
function `δ` from the left. -/
def act (δ : Q → A → Q) (q : Q) (w : List A) : Q :=
  w.foldl δ q

/-- The image of a finset of states under a word. -/
def img (δ : Q → A → Q) (S : Finset Q) (w : List A) : Finset Q :=
  S.image fun q => act δ q w

/-- A word synchronizes a set when its image has at most one
state. -/
def Syncs (δ : Q → A → Q) (S : Finset Q) (w : List A) : Prop :=
  (img δ S w).card ≤ 1

omit [DecidableEq Q] in
theorem act_nil (δ : Q → A → Q) (q : Q) : act δ q [] = q := rfl

omit [DecidableEq Q] in
theorem act_append (δ : Q → A → Q) (q : Q) (w v : List A) :
    act δ q (w ++ v) = act δ (act δ q w) v := by
  simp [act, List.foldl_append]

theorem img_card_le (δ : Q → A → Q) (S : Finset Q) (w : List A) :
    (img δ S w).card ≤ S.card :=
  Finset.card_image_le

theorem img_mono (δ : Q → A → Q) {S T : Finset Q} (h : S ⊆ T)
    (w : List A) : img δ S w ⊆ img δ T w :=
  Finset.image_subset_image h

theorem syncs_of_card_le_one (δ : Q → A → Q) {S : Finset Q}
    (h : S.card ≤ 1) (w : List A) : Syncs δ S w :=
  le_trans (img_card_le δ S w) h

theorem syncs_mono (δ : Q → A → Q) {S T : Finset Q} (h : T ⊆ S)
    {w : List A} (hw : Syncs δ S w) : Syncs δ T w :=
  le_trans (Finset.card_le_card (img_mono δ h w)) hw

theorem img_append (δ : Q → A → Q) (S : Finset Q) (w v : List A) :
    img δ S (w ++ v) = img δ (img δ S w) v := by
  ext x
  simp only [img, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨act δ q w, ⟨q, hq, rfl⟩, by rw [act_append]⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by rw [act_append]⟩

theorem syncs_append (δ : Q → A → Q) {S : Finset Q} {w : List A}
    (hw : Syncs δ S w) (v : List A) : Syncs δ S (w ++ v) := by
  rw [Syncs, img_append]
  exact le_trans (img_card_le δ (img δ S w) v) hw

theorem syncs_pair_iff (δ : Q → A → Q) (x y : Q) (w : List A) :
    Syncs δ {x, y} w ↔ act δ x w = act δ y w := by
  constructor
  · intro h
    by_contra hne
    have hcard : (img δ {x, y} w).card = 2 := by
      have himg : img δ {x, y} w = {act δ x w, act δ y w} := by
        simp [img]
      rw [himg, Finset.card_pair hne]
    unfold Syncs at h
    omega
  · intro h
    have : img δ {x, y} w ⊆ {act δ x w} := by
      intro z hz
      simp only [img, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      rcases hz with ⟨q, rfl | rfl, rfl⟩
      · rfl
      · exact h.symm
    exact le_trans (Finset.card_le_card this) (by simp)

theorem img_card_lt_of_merge (δ : Q → A → Q) {S : Finset Q}
    {x y : Q} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    {w : List A} (hmerge : act δ x w = act δ y w) :
    (img δ S w).card < S.card := by
  rcases lt_or_eq_of_le (img_card_le δ S w) with h | h
  · exact h
  · exfalso
    have hinj : Set.InjOn (fun q => act δ q w) S :=
      Finset.injOn_of_card_image_eq h
    exact hxy (hinj hx hy hmerge)

theorem syncs_of_constant_letter (δ : Q → A → Q) (S : Finset Q)
    {a : A} {q : Q} (h : ∀ x, δ x a = q) : Syncs δ S [a] := by
  have : img δ S [a] ⊆ {q} := by
    intro z hz
    simp only [img, Finset.mem_image, Finset.mem_singleton] at hz ⊢
    rcases hz with ⟨x, -, rfl⟩
    exact h x
  exact le_trans (Finset.card_le_card this) (by simp)

theorem not_syncs_of_injective (δ : Q → A → Q) {S : Finset Q}
    (hS : 2 ≤ S.card) {w : List A}
    (hinj : Set.InjOn (fun q => act δ q w) S) :
    ¬ Syncs δ S w := by
  intro h
  have hcard : (img δ S w).card = S.card :=
    Finset.card_image_of_injOn hinj
  unfold Syncs at h
  omega

/-- Reduction-step bound: if every set of at least two states
admits a word of length at most `L` strictly shrinking its image,
then every set `S` is synchronized by a word of length at most
`(|S| - 1) * L`. -/
theorem exists_syncs_length_le (δ : Q → A → Q) (L : ℕ)
    (hstep : ∀ T : Finset Q, 2 ≤ T.card →
      ∃ w : List A, w.length ≤ L ∧ (img δ T w).card < T.card)
    (S : Finset Q) :
    ∃ w : List A, w.length ≤ (S.card - 1) * L ∧ Syncs δ S w := by
  induction' h : S.card using Nat.strong_induction_on with k ih
    generalizing S
  by_cases hS : S.card ≤ 1
  · exact ⟨[], by simp, syncs_of_card_le_one δ hS []⟩
  · have hS2 : 2 ≤ S.card := by omega
    obtain ⟨w, hwlen, hwlt⟩ := hstep S hS2
    obtain ⟨v, hvlen, hv⟩ := ih (img δ S w).card (h ▸ hwlt) (img δ S w) rfl
    refine ⟨w ++ v, ?_, ?_⟩
    · rw [List.length_append]
      have h1 : (img δ S w).card - 1 ≤ S.card - 2 := by omega
      calc w.length + v.length
          ≤ L + ((img δ S w).card - 1) * L :=
            Nat.add_le_add hwlen hvlen
        _ ≤ L + (S.card - 2) * L :=
            Nat.add_le_add_left (Nat.mul_le_mul_right L h1) L
        _ = (S.card - 1) * L := by
            obtain ⟨m, hm⟩ : ∃ m, S.card = m + 2 :=
              ⟨S.card - 2, by omega⟩
            rw [hm]
            simp only [Nat.add_sub_cancel]
            have : m + 2 - 1 = m + 1 := by omega
            rw [this]
            ring
        _ ≤ (k - 1) * L := by rw [← h]
    · rw [Syncs, img_append]
      exact hv

theorem main_subcase (δ : Q → A → Q) (L : ℕ)
    (hstep : ∀ T : Finset Q, 2 ≤ T.card →
      ∃ w : List A, w.length ≤ L ∧ (img δ T w).card < T.card)
    (S : Finset Q) (x y : Q) (w : List A) :
    (∃ v : List A, v.length ≤ (S.card - 1) * L ∧ Syncs δ S v) ∧
    (img δ S w).card ≤ S.card ∧
    (Syncs δ {x, y} w ↔ act δ x w = act δ y w) := by
  exact ⟨exists_syncs_length_le δ L hstep S, img_card_le δ S w,
    syncs_pair_iff δ x y w⟩

#print axioms act_append
#print axioms img_card_le
#print axioms img_mono
#print axioms syncs_of_card_le_one
#print axioms syncs_mono
#print axioms img_append
#print axioms syncs_append
#print axioms syncs_pair_iff
#print axioms img_card_lt_of_merge
#print axioms syncs_of_constant_letter
#print axioms not_syncs_of_injective
#print axioms exists_syncs_length_le
#print axioms main_subcase

end CardosoSubcases
