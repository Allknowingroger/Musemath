import Mathlib.Tactic

/-!
# g-thomasse-charbit — subcases (explicitly non-progress)

The posed target is the Thomassé–Charbit in-degree bound for
alpha-majority digraphs (a special case of the
Caccetta–Häggkvist conjecture).  Nothing here proves that
bound in general.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target under any
upstream definitions (the extracted statement was a
placeholder skeleton, withheld).

Proved here, explicitly non-progress:
* total in-degree equals total out-degree
  (`sum_indeg_eq_sum_outdeg`);
* some vertex has in-degree at most any uniform out-degree
  bound (`exists_indeg_le_of_forall_outdeg_le`), and some
  vertex has in-degree at most its own out-degree
  (`exists_indeg_le_outdeg`);
* the tournament (`s = 2`) case: in a tournament on `n`
  vertices some vertex has `2 * indeg ≤ n - 1`
  (`indeg_add_outdeg_tournament`, `main_subcase`);
* alpha-majority arcs from an election are oriented when
  the threshold is at least half the voters
  (`count_add_count`, `arc_oriented`, `arc_irrefl`).
-/

namespace ThomasseCharbitSubcases

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

/-- In-degree of `v` in the digraph with arc relation `R`. -/
def indeg (v : V) : ℕ := (univ.filter fun u => R u v).card

/-- Out-degree of `u` in the digraph with arc relation `R`. -/
def outdeg (u : V) : ℕ := (univ.filter fun v => R u v).card

omit [DecidableEq V] in
theorem sum_indeg_eq_sum_outdeg :
    ∑ v, indeg R v = ∑ u, outdeg R u := by
  simp only [indeg, outdeg, card_filter]
  exact Finset.sum_comm

omit [DecidableEq V] in
theorem exists_indeg_le_of_forall_outdeg_le [Nonempty V] {d : ℕ}
    (h : ∀ u, outdeg R u ≤ d) : ∃ v, indeg R v ≤ d := by
  by_contra hc
  push Not at hc
  have h1 : ∑ u, outdeg R u ≤ Fintype.card V * d := by
    calc ∑ u, outdeg R u ≤ ∑ _u : V, d :=
          Finset.sum_le_sum fun u _ => h u
      _ = Fintype.card V * d := by simp
  have h2 : Fintype.card V * d < ∑ v, indeg R v := by
    calc Fintype.card V * d = ∑ _v : V, d := by simp
      _ < ∑ v, indeg R v :=
          Finset.sum_lt_sum_of_nonempty univ_nonempty
            fun v _ => hc v
  have h3 := sum_indeg_eq_sum_outdeg R
  omega

omit [DecidableEq V] in
theorem exists_indeg_le_outdeg [Nonempty V] :
    ∃ v, indeg R v ≤ outdeg R v := by
  by_contra hc
  push Not at hc
  have h1 : ∑ v, outdeg R v < ∑ v, indeg R v :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun v _ => hc v
  have h2 := sum_indeg_eq_sum_outdeg R
  omega

theorem indeg_add_outdeg_tournament
    (hloop : ∀ v, ¬ R v v)
    (horient : ∀ u v, R u v → ¬ R v u)
    (hcomplete : ∀ u v, u ≠ v → R u v ∨ R v u) (v : V) :
    indeg R v + outdeg R v = Fintype.card V - 1 := by
  have hdisj : Disjoint (univ.filter fun u => R u v)
      (univ.filter fun u => R v u) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact horient u v hu hu'
  have hunion : (univ.filter fun u => R u v) ∪
      (univ.filter fun u => R v u) = univ.erase v := by
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and,
      mem_erase]
    constructor
    · rintro (h | h)
      · exact ⟨fun huv => hloop v (huv ▸ h), trivial⟩
      · exact ⟨fun huv => hloop v (huv ▸ h), trivial⟩
    · rintro ⟨huv, -⟩
      rcases hcomplete u v huv with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  simp only [indeg, outdeg]
  rw [hcard]
  simp

/-- The tournament (`s = 2`) case of the in-degree bound. -/
theorem main_subcase [Nonempty V]
    (hloop : ∀ v, ¬ R v v)
    (horient : ∀ u v, R u v → ¬ R v u)
    (hcomplete : ∀ u v, u ≠ v → R u v ∨ R v u) :
    ∃ v, 2 * indeg R v ≤ Fintype.card V - 1 := by
  obtain ⟨v, hv⟩ := exists_indeg_le_outdeg R
  refine ⟨v, ?_⟩
  have h := indeg_add_outdeg_tournament R hloop horient
    hcomplete v
  omega

section Election

variable {W : Type*} [Fintype W]
variable (pref : W → V → V → Prop) [∀ w, DecidableRel (pref w)]

/-- Number of voters preferring `i` to `j`. -/
def count (i j : V) : ℕ := (univ.filter fun w => pref w i j).card

/-- The threshold-majority arc: more than `t` voters prefer
`i` to `j`. -/
def arc (t : ℕ) (i j : V) : Prop := t < count pref i j

omit [Fintype V] [DecidableEq V] in
theorem count_add_count {i j : V} (_hij : i ≠ j)
    (hanti : ∀ w, pref w i j ↔ ¬ pref w j i) :
    count pref i j + count pref j i = Fintype.card W := by
  have hfilter : (univ.filter fun w => pref w j i) =
      univ.filter fun w => ¬ pref w i j := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h hij
      exact (hanti w).mp hij h
    · intro h
      by_contra hji
      exact h ((hanti w).mpr hji)
  unfold count
  rw [hfilter]
  simpa using Finset.card_filter_add_card_filter_not (s := (univ : Finset W)) (p := fun w => pref w i j)

omit [Fintype V] [DecidableEq V] in
theorem arc_oriented {t : ℕ} (ht : Fintype.card W ≤ 2 * t)
    {i j : V} (hij : i ≠ j)
    (hanti : ∀ w, pref w i j ↔ ¬ pref w j i) :
    arc pref t i j → ¬ arc pref t j i := by
  intro h1 h2
  have h := count_add_count pref hij hanti
  unfold arc at h1 h2
  omega

omit [Fintype V] [DecidableEq V] in
theorem arc_irrefl {t : ℕ} (i : V)
    (hself : ∀ w, ¬ pref w i i) : ¬ arc pref t i i := by
  unfold arc count
  simp [hself]

end Election

end ThomasseCharbitSubcases

#print axioms ThomasseCharbitSubcases.sum_indeg_eq_sum_outdeg
#print axioms ThomasseCharbitSubcases.exists_indeg_le_of_forall_outdeg_le
#print axioms ThomasseCharbitSubcases.exists_indeg_le_outdeg
#print axioms ThomasseCharbitSubcases.indeg_add_outdeg_tournament
#print axioms ThomasseCharbitSubcases.arc_oriented
#print axioms ThomasseCharbitSubcases.main_subcase
