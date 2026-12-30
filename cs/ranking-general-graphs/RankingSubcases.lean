import Mathlib.Tactic

/-!
# ranking-general-graphs — subcases (explicitly non-progress)

Stated problem (title): how good is the Ranking algorithm for
matchings?  Own explicit definitions below; not claimed as a proof
of the posed target.  The competitive ratio of Ranking (catalogue
known: between 0.635 and 0.72355, upper claimed Dec 2026) is
untouched; only elementary shadows are formalised: matching
cardinality bounds, the maximal-matching half bound (every maximal
matching has at least half the size of any other matching), the
number of rankings, monotone growth of an online matched set, the
greedy extension step, and catalogue-constant arithmetic.

Genuine attempt (side probe, ranking127_search.py, not formalised):
exact expected Ranking matching size over all permutations for
small graphs — complete bipartite K_{n,n} ratio 1; nested
neighbourhoods ratio 0.75/0.722/0.698/0.685/0.676/0.670/0.665 at
n = 2..8, Monte Carlo 0.647/0.638/0.634 at n = 20/50/100,
approaching the 1 - 1/e scale; path ratio 0.834/0.875 at n = 6/8.
No improved ratio bound and no worse instance family found.
-/

namespace RankingSubcases

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A matching: a finset of edges with distinct left endpoints and
distinct right endpoints. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  Set.InjOn Prod.fst (M : Set (α × β)) ∧ Set.InjOn Prod.snd (M : Set (α × β))

omit [DecidableEq β] in
theorem matching_card_le_left (M : Finset (α × β)) (hM : IsMatching M) :
    M.card ≤ (M.image Prod.fst).card := by
  rw [card_image_of_injOn hM.1]

omit [DecidableEq β] in
theorem matching_card_le_univ_left [Fintype α] (M : Finset (α × β))
    (hM : IsMatching M) : M.card ≤ Fintype.card α := by
  calc M.card = (M.image Prod.fst).card := (card_image_of_injOn hM.1).symm
    _ ≤ Fintype.card α := by
        rw [← card_univ]; exact card_le_card (subset_univ _)

omit [DecidableEq α] in
theorem matching_card_le_univ_right [Fintype β] (M : Finset (α × β))
    (hM : IsMatching M) : M.card ≤ Fintype.card β := by
  calc M.card = (M.image Prod.snd).card := (card_image_of_injOn hM.2).symm
    _ ≤ Fintype.card β := by
        rw [← card_univ]; exact card_le_card (subset_univ _)

omit [DecidableEq α] [DecidableEq β] in
theorem matching_subset {M N : Finset (α × β)} (h : M ⊆ N)
    (hN : IsMatching N) : IsMatching M :=
  ⟨hN.1.mono h, hN.2.mono h⟩

omit [DecidableEq α] [DecidableEq β] in
theorem matching_empty : IsMatching (∅ : Finset (α × β)) := by
  refine ⟨?_, ?_⟩ <;> simp [Set.InjOn]

omit [DecidableEq α] [DecidableEq β] in
theorem matching_singleton (e : α × β) : IsMatching {e} := by
  refine ⟨?_, ?_⟩ <;> simp [Set.InjOn]

/-- Extending a matching by an edge whose endpoints are both fresh
keeps it a matching: the greedy/Ranking step. -/
theorem matching_insert {M : Finset (α × β)} {e : α × β}
    (hM : IsMatching M)
    (h1 : ∀ m ∈ M, m.1 ≠ e.1) (h2 : ∀ m ∈ M, m.2 ≠ e.2) :
    IsMatching (insert e M) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h1 y hy)
    · exact absurd hxy (h1 x hx)
    · exact hM.1 hx hy hxy
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h2 y hy)
    · exact absurd hxy (h2 x hx)
    · exact hM.2 hx hy hxy

/-- The maximal-matching half bound: if every edge of `N` shares an
endpoint with some edge of `M`, then `|N| ≤ 2|M|`.  In particular a
maximal matching is a 1/2-approximation, far below Ranking's ratio. -/
theorem card_le_two_mul_of_maximal {M N : Finset (α × β)}
    (hN : IsMatching N)
    (hmax : ∀ e ∈ N, ∃ m ∈ M, e.1 = m.1 ∨ e.2 = m.2) :
    N.card ≤ 2 * M.card := by
  classical
  set N1 := N.filter (fun e => ∃ m ∈ M, e.1 = m.1) with hN1
  set N2 := N.filter (fun e => ∃ m ∈ M, e.2 = m.2) with hN2
  have hsub : N ⊆ N1 ∪ N2 := by
    intro e he
    obtain ⟨m, hm, h | h⟩ := hmax e he
    · exact mem_union_left _ (mem_filter.mpr ⟨he, m, hm, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, m, hm, h⟩)
  have hcard1 : N1.card ≤ M.card := by
    calc N1.card ≤ (M.image Prod.fst).card := by
          apply card_le_card_of_injOn Prod.fst
          · intro e he
            obtain ⟨-, m, hm, h⟩ := mem_filter.mp he
            exact mem_image.mpr ⟨m, hm, h.symm⟩
          · intro x hx y hy hxy
            exact hN.1 (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
      _ ≤ M.card := card_image_le
  have hcard2 : N2.card ≤ M.card := by
    calc N2.card ≤ (M.image Prod.snd).card := by
          apply card_le_card_of_injOn Prod.snd
          · intro e he
            obtain ⟨-, m, hm, h⟩ := mem_filter.mp he
            exact mem_image.mpr ⟨m, hm, h.symm⟩
          · intro x hx y hy hxy
            exact hN.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
      _ ≤ M.card := card_image_le
  calc N.card ≤ (N1 ∪ N2).card := card_le_card hsub
    _ ≤ N1.card + N2.card := card_union_le _ _
    _ ≤ 2 * M.card := by omega

/-- Number of rankings of `n` offline vertices. -/
theorem card_rankings (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
  simp [Fintype.card_perm]

omit [DecidableEq α] [DecidableEq β] in
/-- An online matched set only grows, by at most one edge per
arrival: after `t` arrivals at most `t` edges are matched. -/
theorem card_le_of_step_le {s : ℕ → Finset (α × β)}
    (h0 : s 0 = ∅)
    (hstep : ∀ t, (s (t + 1)).card ≤ (s t).card + 1) (t : ℕ) :
    (s t).card ≤ t := by
  induction t with
  | zero => simp [h0]
  | succ t ih => exact le_trans (hstep t) (by omega)

omit [DecidableEq α] [DecidableEq β] in
theorem card_mono_of_subset_step {s : ℕ → Finset (α × β)}
    (hstep : ∀ t, s t ⊆ s (t + 1)) {a b : ℕ} (hab : a ≤ b) :
    s a ⊆ s b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      simp [ha]
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Subset.rfl
      · exact (ih (by omega)).trans (hstep b)

/-- Catalogue constants: the known window for Ranking's ratio. -/
theorem constants_gap : (635 : ℚ) / 1000 < 72355 / 100000 := by norm_num

theorem constants_lt_one : (72355 : ℚ) / 100000 < 1 := by norm_num

theorem half_lt_lower : (1 : ℚ) / 2 < 635 / 1000 := by norm_num

theorem main_subcase :
    (∀ M N : Finset (α × β), IsMatching N →
      (∀ e ∈ N, ∃ m ∈ M, e.1 = m.1 ∨ e.2 = m.2) →
      N.card ≤ 2 * M.card) ∧
    (∀ n : ℕ, Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n) ∧
    (635 : ℚ) / 1000 < 72355 / 100000 :=
  ⟨fun _ _ hN hmax => card_le_two_mul_of_maximal hN hmax,
   card_rankings, constants_gap⟩

#print axioms matching_card_le_univ_left
#print axioms matching_insert
#print axioms card_le_two_mul_of_maximal
#print axioms card_rankings
#print axioms card_le_of_step_le
#print axioms card_mono_of_subset_step
#print axioms main_subcase

end RankingSubcases
