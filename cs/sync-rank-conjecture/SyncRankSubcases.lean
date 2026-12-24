import Mathlib.Tactic

/-!
# sync-rank-conjecture — subcases (explicitly non-progress)

The posed target is the rank conjecture: if a synchronising-type
automaton on `n` states has a word whose image has size `r`
(the smallest reachable image), then some word of length at most
`(n - r) ^ 2` reaches an image of size `r`.  Nothing here settles
that question in general.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  Letters act on `Fin n`; a word acts by applying its
letters from left to right; the rank of a word is the cardinality
of its image.

Proved here, explicitly non-progress:
* the empty word has rank `n` (`rank_nil`);
* rank never increases under appending or prepending a word
  (`rank_append_le_left`, `rank_append_le_right`), and in
  particular rank is at most `n` (`rank_le`);
* a word of rank `n` acts bijectively (`bijective_of_rank_eq`);
* either some single letter has rank at most `n - 1`, or every
  letter acts bijectively (`exists_letter_rank_le_or_all_bijective`);
* consequently the `(n - r) ^ 2` bound holds whenever `r ≥ n - 1`,
  unless every letter is bijective, in which case every word has
  rank `n` (`bound_of_le_rank_add_one`, `rank_eq_of_all_bijective`);
* sharpness data: an explicit 4-state, 2-letter automaton with a
  word of length `9 = (4 - 1) ^ 2` and rank `1`, and a word of
  length `4 = (4 - 2) ^ 2` and rank `2` (`example_rank_one`,
  `example_rank_two`).
-/

namespace SyncRankSubcases

variable {n k : ℕ} (δ : Fin k → Fin n → Fin n)

/-- Action of a word, letters applied left to right. -/
def act : List (Fin k) → Fin n → Fin n
  | [], x => x
  | a :: w, x => act w (δ a x)

/-- Rank of a word: size of its image. -/
def rank (w : List (Fin k)) : ℕ :=
  (Finset.univ.image (act δ w)).card

theorem act_nil (x : Fin n) : act δ [] x = x := rfl

theorem act_cons (a : Fin k) (w : List (Fin k)) (x : Fin n) :
    act δ (a :: w) x = act δ w (δ a x) := rfl

theorem act_append (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (x := δ a x)

theorem rank_nil : rank δ [] = n := by
  simp [rank, act]

theorem rank_le (w : List (Fin k)) : rank δ w ≤ n := by
  unfold rank
  calc (Finset.univ.image (act δ w)).card
      ≤ Finset.univ.card := Finset.card_image_le
    _ = n := by simp

theorem rank_append_le_left (u v : List (Fin k)) :
    rank δ (u ++ v) ≤ rank δ u := by
  unfold rank
  have h : Finset.univ.image (act δ (u ++ v))
      = (Finset.univ.image (act δ u)).image (act δ v) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨act δ u x, ⟨x, rfl⟩, by rw [act_append]⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by rw [act_append]⟩
  rw [h]
  exact Finset.card_image_le

theorem rank_append_le_right (u v : List (Fin k)) :
    rank δ (u ++ v) ≤ rank δ v := by
  unfold rank
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨x, rfl⟩ := hy
  exact ⟨act δ u x, by rw [act_append]⟩

theorem bijective_of_rank_eq {w : List (Fin k)} (h : rank δ w = n) :
    Function.Bijective (act δ w) := by
  have hinj : Function.Injective (act δ w) := by
    have hcard : (Finset.univ.image (act δ w)).card = (Finset.univ : Finset (Fin n)).card := by
      unfold rank at h
      rw [h]
      simp
    have hinjon := Finset.card_image_iff.mp hcard
    intro x y hxy
    exact hinjon (Finset.mem_univ x) (Finset.mem_univ y) hxy
  exact Finite.injective_iff_bijective.mp hinj

theorem rank_eq_of_bijective {w : List (Fin k)}
    (h : Function.Bijective (act δ w)) : rank δ w = n := by
  unfold rank
  rw [Finset.card_image_of_injective _ h.injective]
  simp

theorem rank_eq_of_all_bijective
    (h : ∀ a : Fin k, Function.Bijective (δ a)) (w : List (Fin k)) :
    rank δ w = n := by
  apply rank_eq_of_bijective
  induction w with
  | nil => exact Function.bijective_id
  | cons a w ih =>
      have : act δ (a :: w) = act δ w ∘ δ a := rfl
      rw [this]
      exact ih.comp (h a)

theorem exists_letter_rank_le_or_all_bijective :
    (∃ a : Fin k, rank δ [a] ≤ n - 1) ∨
      ∀ a : Fin k, Function.Bijective (δ a) := by
  by_cases h : ∃ a : Fin k, ¬ Function.Injective (δ a)
  · left
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ?_⟩
    have hlt : rank δ [a] < n := by
      unfold rank
      have hact : act δ [a] = δ a := rfl
      rw [hact]
      have hcard : (Finset.univ.image (δ a)).card < (Finset.univ : Finset (Fin n)).card := by
        by_contra hcon
        push Not at hcon
        apply ha
        have heq : (Finset.univ.image (δ a)).card = (Finset.univ : Finset (Fin n)).card :=
          le_antisymm Finset.card_image_le hcon
        have hinjon := Finset.card_image_iff.mp heq
        intro x y hxy
        exact hinjon (Finset.mem_univ x) (Finset.mem_univ y) hxy
      simpa using hcard
    omega
  · right
    push Not at h
    intro a
    exact Finite.injective_iff_bijective.mp (h a)

/-- The `(n - r) ^ 2` bound for `r ≥ n - 1`, unless every letter
is bijective (in which case no word has rank below `n`). -/
theorem bound_of_le_rank_add_one {r : ℕ} (hr : n ≤ r + 1) :
    (∃ w : List (Fin k), w.length ≤ (n - r) ^ 2 ∧ rank δ w ≤ r) ∨
      ∀ a : Fin k, Function.Bijective (δ a) := by
  rcases exists_letter_rank_le_or_all_bijective δ with ⟨a, ha⟩ | hbij
  · left
    by_cases hrn : n ≤ r
    · refine ⟨[], by simp, ?_⟩
      rw [rank_nil]
      exact hrn
    · have hnr : n - r = 1 := by omega
      refine ⟨[a], by simp [hnr], ?_⟩
      have : n - 1 ≤ r := by omega
      omega
  · right
    exact hbij

/-- Explicit sharpness example on four states. -/
def exampleδ : Fin 2 → Fin 4 → Fin 4
  | 0, x => ![0, 0, 2, 3] x
  | 1, x => ![2, 0, 3, 1] x
  | _, x => x

theorem example_rank_two :
    rank exampleδ [0, 1, 1, 0] = 2 ∧ ([0, 1, 1, 0] : List (Fin 2)).length = (4 - 2) ^ 2 := by
  constructor
  · decide
  · rfl

theorem example_rank_one :
    rank exampleδ [0, 1, 1, 1, 0, 1, 1, 1, 0] = 1 ∧
      ([0, 1, 1, 1, 0, 1, 1, 1, 0] : List (Fin 2)).length = (4 - 1) ^ 2 := by
  constructor
  · decide
  · rfl

theorem main_subcase {r : ℕ} (hr : n ≤ r + 1) :
    ((∃ w : List (Fin k), w.length ≤ (n - r) ^ 2 ∧ rank δ w ≤ r) ∨
      ∀ a : Fin k, Function.Bijective (δ a)) ∧
      rank δ [] = n ∧
      (∀ u v : List (Fin k), rank δ (u ++ v) ≤ rank δ u ∧
        rank δ (u ++ v) ≤ rank δ v) :=
  ⟨bound_of_le_rank_add_one δ hr, rank_nil δ,
    fun u v => ⟨rank_append_le_left δ u v, rank_append_le_right δ u v⟩⟩

#print axioms rank_nil
#print axioms rank_append_le_left
#print axioms rank_append_le_right
#print axioms bijective_of_rank_eq
#print axioms rank_eq_of_all_bijective
#print axioms exists_letter_rank_le_or_all_bijective
#print axioms bound_of_le_rank_add_one
#print axioms example_rank_two
#print axioms example_rank_one
#print axioms main_subcase

end SyncRankSubcases
