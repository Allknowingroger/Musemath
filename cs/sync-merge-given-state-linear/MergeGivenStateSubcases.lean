import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# sync-merge-given-state-linear — non-progress subcases (entry 542)

Own explicit definitions.  Whether a given state of an
`n`-state synchronizing automaton can always be merged with
another state by a word of linear length is untouched; no
linear-length merging word and no superlinear lower-bound
family is proved here.  Catalogue known: upper bound
`n^2/4 + O(n^(5/3))`, and the constant must be at least `4/3`.

Proved, for an abstract deterministic automaton
`δ : Q → A → Q` with `run` extending `δ` to words and
`Merges δ w s t` meaning `w` sends `s` and `t` to the same
state: runs compose over concatenation, merging is reflexive
and symmetric and persists under extension of the word, the
empty word merges exactly equal states, the image of the
state set under a word never grows and shrinks monotonically
under extension, an image smaller than the state set forces
some pair to merge, a word merging every pair has image of
size at most one and conversely, the number of ordered
off-diagonal state pairs is at most `n^2`, a shortest merging
word exists whenever some merging word does and none of its
proper prefixes merges, and the scaled catalogue window
`16n < 3n^2` (that is, `4n/3 < n^2/4`) holds for `n ≥ 6`.
-/

namespace MergeGivenStateSubcases

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] (δ : Q → A → Q)

/-- Extend a transition function to words, reading left to
right. -/
def run : Q → List A → Q
  | q, [] => q
  | q, a :: w => run (δ q a) w

/-- The word `w` merges states `s` and `t`. -/
def Merges (w : List A) (s t : Q) : Prop :=
  run δ s w = run δ t w

omit [DecidableEq Q] [Fintype Q] in
theorem run_nil (q : Q) : run δ q [] = q := rfl

omit [DecidableEq Q] [Fintype Q] in
theorem run_cons (q : Q) (a : A) (w : List A) :
    run δ q (a :: w) = run δ (δ q a) w := rfl

omit [DecidableEq Q] [Fintype Q] in
theorem run_append (q : Q) (w v : List A) :
    run δ q (w ++ v) = run δ (run δ q w) v := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (q := δ q a)

omit [DecidableEq Q] [Fintype Q] in
theorem run_singleton (q : Q) (a : A) :
    run δ q [a] = δ q a := rfl

omit [DecidableEq Q] [Fintype Q] in
theorem merges_refl (w : List A) (s : Q) : Merges δ w s s := rfl

omit [DecidableEq Q] [Fintype Q] in
theorem merges_symm {w : List A} {s t : Q}
    (h : Merges δ w s t) : Merges δ w t s := h.symm

omit [DecidableEq Q] [Fintype Q] in
theorem merges_append {w : List A} {s t : Q}
    (h : Merges δ w s t) (v : List A) :
    Merges δ (w ++ v) s t := by
  unfold Merges at h ⊢
  rw [run_append, run_append, h]

omit [DecidableEq Q] [Fintype Q] in
theorem merges_nil_iff {s t : Q} :
    Merges δ [] s t ↔ s = t := Iff.rfl

/-- The image of the whole state set under a word. -/
def image (w : List A) : Finset Q :=
  Finset.univ.image (fun q => run δ q w)

theorem card_image_le (w : List A) :
    (image δ w).card ≤ Fintype.card Q := by
  unfold image
  exact le_trans Finset.card_image_le (le_of_eq Finset.card_univ)

theorem card_image_append_le (w v : List A) :
    (image δ (w ++ v)).card ≤ (image δ w).card := by
  have h : image δ (w ++ v) =
      (image δ w).image (fun q => run δ q v) := by
    unfold image
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨run δ q w, ⟨q, rfl⟩, by rw [run_append]⟩
    · rintro ⟨y, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, by rw [run_append]⟩
  rw [h]
  exact Finset.card_image_le

theorem exists_pair_merged_of_card_image_lt {w : List A}
    (h : (image δ w).card < Fintype.card Q) :
    ∃ s t : Q, s ≠ t ∧ Merges δ w s t := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (fun q => run δ q w) := by
    intro a b hab
    by_contra hne
    exact hcon a b hne hab
  have hcard : (image δ w).card = Fintype.card Q := by
    unfold image
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact absurd hcard (ne_of_lt h)

theorem card_image_le_one_of_merges_all {w : List A} [Nonempty Q]
    (h : ∀ s t : Q, Merges δ w s t) :
    (image δ w).card ≤ 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty Q›
  apply Finset.card_le_one.mpr
  intro x hx y hy
  unfold image at hx hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact h a b

theorem merges_all_of_card_image_le_one {w : List A}
    (h : (image δ w).card ≤ 1) (s t : Q) :
    Merges δ w s t := by
  have hs : run δ s w ∈ image δ w :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
  have ht : run δ t w ∈ image δ w :=
    Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
  exact Finset.card_le_one.mp h _ hs _ ht

theorem card_offdiag_le :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Q × Q => p.1 ≠ p.2)).card ≤
      Fintype.card Q * Fintype.card Q := by
  refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  rw [Finset.card_product, Finset.card_univ]

omit [DecidableEq Q] [Fintype Q] in
theorem exists_minimal_merges {s t : Q}
    (h : ∃ w : List A, Merges δ w s t) :
    ∃ w : List A, Merges δ w s t ∧
      ∀ v : List A, Merges δ v s t → w.length ≤ v.length := by
  obtain ⟨w₀, hw₀⟩ := h
  have hex : ∃ k : ℕ, ∃ w : List A, w.length = k ∧
      Merges δ w s t := ⟨w₀.length, w₀, rfl, hw₀⟩
  classical
  obtain ⟨w, hwlen, hw⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun v hv => ?_⟩
  rw [hwlen]
  exact Nat.find_min' hex ⟨v, rfl, hv⟩

omit [DecidableEq Q] [Fintype Q] in
theorem prefix_not_merges_of_minimal {s t : Q} {w : List A}
    (hmin : ∀ v : List A, Merges δ v s t → w.length ≤ v.length)
    {i : ℕ} (hi : i < w.length) :
    ¬ Merges δ (w.take i) s t := by
  intro hpre
  have hle := hmin (w.take i) hpre
  rw [List.length_take] at hle
  omega

theorem constants_window {n : ℕ} (hn : 6 ≤ n) :
    16 * n < 3 * n ^ 2 := by
  have h1 : 16 < 3 * n := by omega
  have h2 : 16 * n < (3 * n) * n :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  calc 16 * n < (3 * n) * n := h2
    _ = 3 * n ^ 2 := by rw [pow_two, mul_assoc]

theorem main_subcase {w v : List A} {s t : Q}
    (h : Merges δ w s t) :
    Merges δ (w ++ v) s t ∧
      (image δ (w ++ v)).card ≤ (image δ w).card ∧
      (image δ w).card ≤ Fintype.card Q :=
  ⟨merges_append δ h v, card_image_append_le δ w v,
   card_image_le δ w⟩

#print axioms run_append
#print axioms merges_append
#print axioms merges_nil_iff
#print axioms card_image_le
#print axioms card_image_append_le
#print axioms exists_pair_merged_of_card_image_lt
#print axioms card_image_le_one_of_merges_all
#print axioms merges_all_of_card_image_le_one
#print axioms card_offdiag_le
#print axioms exists_minimal_merges
#print axioms prefix_not_merges_of_minimal
#print axioms constants_window
#print axioms main_subcase

end MergeGivenStateSubcases
