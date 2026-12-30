import Mathlib.Tactic

/-!
# sync-test-subquadratic — subcases (explicitly non-progress)

Stated problem: can one test in less than quadratic time
whether an automaton can be reset (is synchronizing)?  The
classical pair-automaton test runs in `O(k n²)` for `n`
states and `k` letters; whether `o(n²)` is possible for
fixed `k` (the input has size `Θ(n log n)`) is the open core.

This file uses its own explicit definitions.  It is **not**
claimed as a proof of the posed target: no subquadratic
algorithm and no quadratic lower bound is proved here.

Genuine attempt (side probes, not formalised): all binary
automata on `n = 2, 3, 4` states were enumerated exactly
(16, 729, 65536); synchronizing proportions 0.750, 0.753,
0.786; maximum shortest reset word 1, 4, 9, attaining the
Černý bound `(n-1)²`, with maximum pair-merging depth
1, 3, 6.  For the Černý family the pair-merging depth is
`n(n-1)/2` (checked `n ≤ 12`), so the pair graph itself has
quadratic diameter there, but that does not force a quadratic
test.  Sensitivity: 635/729 automata at `n = 3` and
3561/4000 sampled at `n = 4` have a single-transition change
flipping synchronizability, so no small set of transitions
can be ignored in general; still no `Ω(n²)` lower-bound
route and no subquadratic algorithm found.

Proved subcases, explicitly non-progress (the pair-merging
criterion behind the quadratic test, a reset-length bound
from pair-merging lengths, and elementary obstructions):

* `sync_iff_pairMerge`: synchronizing iff every pair of
  states can be merged by some word;
* `exists_reset_length_le`: if every pair merges within
  length `B`, some reset word has length at most `n * B`
  (`n` the number of states);
* `not_sync_of_pair_never_merges`: one unmergeable pair
  obstructs synchronization;
* `not_sync_of_bijective`: if every letter acts bijectively
  and there are two distinct states, not synchronizing;
* `sync_of_constant_letter`: a constant letter resets in
  one step;
* `main_subcase`.
-/

namespace SyncTest

variable {σ α : Type*}

/-- Action of a word (list of letters) on a state. -/
def act (step : α → σ → σ) : List α → σ → σ
  | [], x => x
  | a :: w, x => act step w (step a x)

theorem act_nil (step : α → σ → σ) (x : σ) :
    act step [] x = x := rfl

theorem act_append (step : α → σ → σ) (u v : List α) (x : σ) :
    act step (u ++ v) x = act step v (act step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (x := step a x)

/-- The automaton is synchronizing: some word sends every
state to one common state. -/
def Sync (step : α → σ → σ) : Prop :=
  ∃ w : List α, ∀ x y : σ, act step w x = act step w y

/-- Every pair of states can be merged by some word. -/
def PairMerge (step : α → σ → σ) : Prop :=
  ∀ x y : σ, ∃ w : List α, act step w x = act step w y

theorem pairMerge_of_sync {step : α → σ → σ} (h : Sync step) :
    PairMerge step := by
  obtain ⟨w, hw⟩ := h
  exact fun x y => ⟨w, hw x y⟩

/-- Merging a whole finite set of states, by induction on
the set: merge the set, then merge the result with the
new state. -/
theorem exists_merge_finset {step : α → σ → σ}
    (h : PairMerge step) (S : Finset σ) :
    ∃ w : List α, ∀ x ∈ S, ∀ y ∈ S, act step w x = act step w y := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨[], by simp⟩
  | insert a S ha ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases hS : S.Nonempty
      · obtain ⟨b, hb⟩ := hS
        obtain ⟨v, hv⟩ := h (act step w a) (act step w b)
        refine ⟨w ++ v, fun x hx y hy => ?_⟩
        rw [act_append, act_append]
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · rw [← hw b hb y hy]; exact hv
        · rw [← hw b hb x hx]; exact hv.symm
        · rw [hw x hx b hb, hw y hy b hb]
      · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst this
        exact ⟨[], by simp⟩

theorem sync_of_pairMerge [Fintype σ] {step : α → σ → σ}
    (h : PairMerge step) : Sync step := by
  obtain ⟨w, hw⟩ := exists_merge_finset h Finset.univ
  exact ⟨w, fun x y => hw x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- The pair-merging criterion: the basis of the classical
quadratic test. -/
theorem sync_iff_pairMerge [Fintype σ] {step : α → σ → σ} :
    Sync step ↔ PairMerge step :=
  ⟨pairMerge_of_sync, sync_of_pairMerge⟩

/-- Quantitative version: merging a finite set costs at
most `|S| * B` letters when each pair merges within `B`. -/
theorem exists_merge_finset_length_le {step : α → σ → σ}
    {B : ℕ} (h : ∀ x y : σ, ∃ w : List α,
      w.length ≤ B ∧ act step w x = act step w y)
    (S : Finset σ) :
    ∃ w : List α, w.length ≤ S.card * B ∧
      ∀ x ∈ S, ∀ y ∈ S, act step w x = act step w y := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a S ha ih =>
      obtain ⟨w, hwlen, hw⟩ := ih
      by_cases hS : S.Nonempty
      · obtain ⟨b, hb⟩ := hS
        obtain ⟨v, hvlen, hv⟩ := h (act step w a) (act step w b)
        refine ⟨w ++ v, ?_, fun x hx y hy => ?_⟩
        · rw [List.length_append, Finset.card_insert_of_notMem ha]
          have := Nat.add_le_add hwlen hvlen
          calc w.length + v.length ≤ S.card * B + B := this
            _ = (S.card + 1) * B := by ring
        · rw [act_append, act_append]
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · rw [← hw b hb y hy]; exact hv
          · rw [← hw b hb x hx]; exact hv.symm
          · rw [hw x hx b hb, hw y hy b hb]
      · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst this
        exact ⟨[], by simp, by simp⟩

/-- If every pair merges within length `B`, there is a
reset word of length at most `n * B`. -/
theorem exists_reset_length_le [Fintype σ] {step : α → σ → σ}
    {B : ℕ} (h : ∀ x y : σ, ∃ w : List α,
      w.length ≤ B ∧ act step w x = act step w y) :
    ∃ w : List α, w.length ≤ Fintype.card σ * B ∧
      ∀ x y : σ, act step w x = act step w y := by
  obtain ⟨w, hwlen, hw⟩ := exists_merge_finset_length_le h Finset.univ
  exact ⟨w, by simpa using hwlen,
    fun x y => hw x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- One pair that no word merges obstructs synchronization. -/
theorem not_sync_of_pair_never_merges {step : α → σ → σ}
    {x y : σ} (h : ∀ w : List α, act step w x ≠ act step w y) :
    ¬ Sync step := by
  rintro ⟨w, hw⟩
  exact h w (hw x y)

theorem act_injective_of_bijective {step : α → σ → σ}
    (h : ∀ a : α, Function.Bijective (step a)) (w : List α) :
    Function.Injective (act step w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih =>
      exact ih.comp (h a).injective

/-- If every letter acts bijectively and there are two
distinct states, the automaton is not synchronizing. -/
theorem not_sync_of_bijective {step : α → σ → σ}
    (h : ∀ a : α, Function.Bijective (step a))
    {x y : σ} (hxy : x ≠ y) : ¬ Sync step := by
  rintro ⟨w, hw⟩
  exact hxy ((act_injective_of_bijective h w) (hw x y))

/-- A constant letter resets in one step. -/
theorem sync_of_constant_letter {step : α → σ → σ}
    (a : α) (c : σ) (h : ∀ x : σ, step a x = c) :
    Sync step :=
  ⟨[a], fun x y => by simp [act, h]⟩

/-- A one-state automaton is synchronizing (empty word). -/
theorem sync_of_subsingleton [Subsingleton σ]
    (step : α → σ → σ) : Sync step :=
  ⟨[], fun x y => Subsingleton.elim x y⟩

theorem main_subcase [Fintype σ] {step : α → σ → σ} {B : ℕ}
    (h : ∀ x y : σ, ∃ w : List α,
      w.length ≤ B ∧ act step w x = act step w y) :
    Sync step ∧ ∃ w : List α,
      w.length ≤ Fintype.card σ * B ∧
      ∀ x y : σ, act step w x = act step w y :=
  ⟨sync_of_pairMerge (fun x y => (h x y).imp fun _ hw => hw.2),
    exists_reset_length_le h⟩

#print axioms sync_iff_pairMerge
#print axioms exists_reset_length_le
#print axioms not_sync_of_pair_never_merges
#print axioms not_sync_of_bijective
#print axioms sync_of_constant_letter
#print axioms main_subcase

end SyncTest
