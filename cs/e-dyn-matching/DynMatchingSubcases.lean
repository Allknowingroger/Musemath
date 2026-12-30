import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# e-dyn-matching — non-progress subcases (entry 543)

Own explicit definitions.  Whether a fully dynamic
`(1 - ε)`-approximate matching can be maintained with
polylogarithmic update time is untouched; no dynamic
algorithm and no update-time lower bound is proved here.
Catalogue known: `(2 - √2) ≈ 0.585` and `1/2 + η`
approximations in polylogarithmic update time, and
`(1 - ε)` with update time `m^{0.5 - Ω(1)}` or
`n / 2^{Ω(√log n)}`.

Proved, for a bipartite matching `M : Finset (α × β)`
(pairwise disjoint left and right endpoints) inside an edge
set `E`: a matching has at most as many edges as left (or
right) vertices; subsets, the empty matching and singletons
are matchings; an edge with both endpoints free can be added
(the greedy repair step after an update); a maximal matching
meets every edge in an endpoint, and hence has at least half
the size of any other matching (the static `1/2`
approximation that dynamic algorithms must beat); deleting
one matched edge or inserting one free edge changes the size
by exactly one; and the catalogue constants satisfy
`1/2 < 2 - √2 < 3/5 < 1`, with `1 - ε > 2 - √2` whenever
`ε < √2 - 1`.
-/

namespace DynMatchingSubcases

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A bipartite matching: left endpoints are pairwise
distinct and right endpoints are pairwise distinct. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  Set.InjOn Prod.fst (M : Set (α × β)) ∧ Set.InjOn Prod.snd (M : Set (α × β))

/-- `M` is maximal inside the edge set `E`: every edge of
`E` shares a left or a right endpoint with an edge of
`M`. -/
def MaximalIn (M E : Finset (α × β)) : Prop :=
  M ⊆ E ∧ ∀ e ∈ E, ∃ m ∈ M, m.1 = e.1 ∨ m.2 = e.2

omit [DecidableEq α] [DecidableEq β] in
theorem matching_empty : IsMatching (∅ : Finset (α × β)) := by
  simp [IsMatching]

omit [DecidableEq α] [DecidableEq β] in
theorem matching_singleton (e : α × β) :
    IsMatching ({e} : Finset (α × β)) := by
  simp [IsMatching]

omit [DecidableEq α] [DecidableEq β] in
theorem matching_subset {M N : Finset (α × β)}
    (hM : IsMatching M) (h : N ⊆ M) : IsMatching N :=
  ⟨hM.1.mono (by exact_mod_cast h), hM.2.mono (by exact_mod_cast h)⟩

omit [DecidableEq α] [DecidableEq β] in
theorem card_le_left [Fintype α] {M : Finset (α × β)}
    (hM : IsMatching M) : M.card ≤ Fintype.card α := by
  have h := Finset.card_le_card_of_injOn Prod.fst
    (fun e _ => Finset.mem_univ e.1)
    (fun e he f hf h => hM.1 (by exact_mod_cast he)
      (by exact_mod_cast hf) h)
  simpa using h

omit [DecidableEq α] [DecidableEq β] in
theorem card_le_right [Fintype β] {M : Finset (α × β)}
    (hM : IsMatching M) : M.card ≤ Fintype.card β := by
  have h := Finset.card_le_card_of_injOn Prod.snd
    (fun e _ => Finset.mem_univ e.2)
    (fun e he f hf h => hM.2 (by exact_mod_cast he)
      (by exact_mod_cast hf) h)
  simpa using h

/-- Greedy repair: an edge whose endpoints are both free
can be added to a matching. -/
theorem matching_insert {M : Finset (α × β)} {e : α × β}
    (hM : IsMatching M)
    (h1 : ∀ m ∈ M, m.1 ≠ e.1) (h2 : ∀ m ∈ M, m.2 ≠ e.2) :
    IsMatching (insert e M) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h1 y hy)
    · exact absurd hxy (h1 x hx)
    · exact hM.1 (by exact_mod_cast hx) (by exact_mod_cast hy) hxy
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h2 y hy)
    · exact absurd hxy (h2 x hx)
    · exact hM.2 (by exact_mod_cast hx) (by exact_mod_cast hy) hxy

theorem card_insert_of_free {M : Finset (α × β)} {e : α × β}
    (h1 : ∀ m ∈ M, m.1 ≠ e.1) :
    (insert e M).card = M.card + 1 := by
  apply Finset.card_insert_of_notMem
  intro he
  exact h1 e he rfl

theorem card_erase_of_mem {M : Finset (α × β)} {e : α × β}
    (he : e ∈ M) : (M.erase e).card + 1 = M.card :=
  Finset.card_erase_add_one he

/-- The static half bound: a maximal matching is at least
half the size of any other matching in the same edge set.
Dynamic `(1 - ε)` maintenance must beat this. -/
theorem card_le_two_mul_of_maximal {M N E : Finset (α × β)}
    (hM : IsMatching M) (hN : IsMatching N)
    (hmax : MaximalIn M E) (hNE : N ⊆ E) :
    N.card ≤ 2 * M.card := by
  classical
  set L := M.image Prod.fst with hL
  set N₁ := N.filter (fun e => e.1 ∈ L) with hN₁
  set N₂ := N.filter (fun e => e.1 ∉ L) with hN₂
  have hsplit : N₁.card + N₂.card = N.card := by
    rw [hN₁, hN₂]
    exact Finset.card_filter_add_card_filter_not _
  have h1 : N₁.card ≤ M.card := by
    have h := Finset.card_le_card_of_injOn Prod.fst
      (s := N₁) (t := L)
      (fun e he => (Finset.mem_filter.mp he).2)
      (fun e he f hf h => hN.1
        (by exact_mod_cast (Finset.mem_filter.mp he).1)
        (by exact_mod_cast (Finset.mem_filter.mp hf).1) h)
    refine h.trans_eq ?_
    rw [hL, Finset.card_image_of_injOn]
    intro e he f hf h
    exact hM.1 (by exact_mod_cast he) (by exact_mod_cast hf) h
  have h2 : N₂.card ≤ M.card := by
    have h := Finset.card_le_card_of_injOn Prod.snd
      (s := N₂) (t := M.image Prod.snd)
      (fun e he => by
        obtain ⟨m, hm, hcase⟩ := hmax.2 e (hNE (Finset.mem_filter.mp he).1)
        rcases hcase with hcase | hcase
        · exfalso
          exact (Finset.mem_filter.mp he).2
            (Finset.mem_image.mpr ⟨m, hm, hcase⟩)
        · exact Finset.mem_image.mpr ⟨m, hm, hcase⟩)
      (fun e he f hf h => hN.2
        (by exact_mod_cast (Finset.mem_filter.mp he).1)
        (by exact_mod_cast (Finset.mem_filter.mp hf).1) h)
    refine h.trans_eq ?_
    rw [Finset.card_image_of_injOn]
    intro e he f hf h
    exact hM.2 (by exact_mod_cast he) (by exact_mod_cast hf) h
  omega

omit [DecidableEq α] [DecidableEq β] in
theorem maximal_of_forall {M E : Finset (α × β)}
    (hsub : M ⊆ E)
    (h : ∀ e ∈ E, e ∈ M ∨ ∃ m ∈ M, m.1 = e.1 ∨ m.2 = e.2) :
    MaximalIn M E := by
  refine ⟨hsub, fun e he => ?_⟩
  rcases h e he with heM | hex
  · exact ⟨e, heM, Or.inl rfl⟩
  · exact hex

omit [DecidableEq α] [DecidableEq β] in
/-- Catalogue constants: the known polylogarithmic-update
ratio `2 - √2` sits strictly between the static maximal
bound `1/2` and `3/5`, hence below `1 - ε` for small
`ε`. -/
theorem constants_window :
    (1 : ℝ) / 2 < 2 - Real.sqrt 2 ∧
    2 - Real.sqrt 2 < 3 / 5 ∧
    (3 : ℝ) / 5 < 1 := by
  have h1 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨by linarith, by linarith, by norm_num⟩

omit [DecidableEq α] [DecidableEq β] in
theorem one_sub_gt_of_lt {ε : ℝ} (hε : ε < Real.sqrt 2 - 1) :
    2 - Real.sqrt 2 < 1 - ε := by linarith

theorem main_subcase {M N E : Finset (α × β)}
    (hM : IsMatching M) (hN : IsMatching N)
    (hmax : MaximalIn M E) (hNE : N ⊆ E) :
    N.card ≤ 2 * M.card ∧
    (1 : ℝ) / 2 < 2 - Real.sqrt 2 ∧
    2 - Real.sqrt 2 < 1 :=
  ⟨card_le_two_mul_of_maximal hM hN hmax hNE,
   constants_window.1, by linarith [constants_window.2.1]⟩

#print axioms matching_empty
#print axioms matching_singleton
#print axioms matching_subset
#print axioms card_le_left
#print axioms card_le_right
#print axioms matching_insert
#print axioms card_insert_of_free
#print axioms card_erase_of_mem
#print axioms card_le_two_mul_of_maximal
#print axioms maximal_of_forall
#print axioms constants_window
#print axioms one_sub_gt_of_lt
#print axioms main_subcase

end DynMatchingSubcases
