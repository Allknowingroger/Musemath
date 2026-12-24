import Mathlib.Tactic

/-!
# online-makespan-four-machines — subcases (explicitly non-progress)

The posed target is the best competitive ratio for online
makespan scheduling on four machines (known between about
1.73254 and 26/15).  Nothing here improves either side.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target.

Genuine attempt (side probes, not formalised; see the evidence
README): exact adversary-tree search over small integer job
sizes (depths 6–9) guaranteed only ratio 3/2, far from the
known lower bound; no upper-bound construction was found.

Proved here, explicitly non-progress:
* some machine carries at least a quarter of the total load
  (`exists_load_ge_quarter`);
* the list-scheduling criterion: if every final load is at
  least `M - p` for the last job `p` on a busiest machine,
  then `M ≤ 7/4 * opt` (`list_scheduling_criterion`), the
  classical Graham bound for four machines in criterion form;
* an explicit adversary: four unit jobs then a job of size 2
  force either a load of 2 after the unit jobs (optimum 1)
  or a load of 3 at the end (optimum 2), a 3/2 lower bound
  in disjunctive form (`adversary_three_halves`).
-/

namespace MakespanSubcases

/-- Some machine carries at least a quarter of the total. -/
theorem exists_load_ge_quarter (L : Fin 4 → ℚ) :
    ∃ i, (∑ j, L j) / 4 ≤ L i := by
  by_contra h
  push Not at h
  have hsum : ∑ j, L j < ∑ _j : Fin 4, (∑ j, L j) / 4 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun j _ => h j)
  simp at hsum
  linarith

/-- List-scheduling criterion for four machines.  `M` is the
makespan, `p` the size of the last job placed on a busiest
machine (so every machine load at that moment, hence the
total, is at least `4 * (M - p) + p`), and `opt` bounds the
total by `4 * opt` and the job by `p ≤ opt`.  Then Graham's
`7/4` bound follows. -/
theorem list_scheduling_criterion {M p total opt : ℚ}
    (htotal : 4 * M - 3 * p ≤ total)
    (hopt_total : total ≤ 4 * opt)
    (hopt_job : p ≤ opt) :
    M ≤ 7 / 4 * opt := by
  linarith

/-- Job sizes for the explicit adversary: four unit jobs,
then one job of size 2. -/
def advSize : Fin 5 → ℚ := ![1, 1, 1, 1, 2]

/-- Load of machine `i` under assignment `a`, counting only
the first four (unit) jobs. -/
def prefixLoad (a : Fin 5 → Fin 4) (i : Fin 4) : ℚ :=
  ∑ j : Fin 4, if a j.castSucc = i then (1 : ℚ) else 0

/-- Load of machine `i` under assignment `a`, all five jobs. -/
def fullLoad (a : Fin 5 → Fin 4) (i : Fin 4) : ℚ :=
  ∑ j : Fin 5, if a j = i then advSize j else 0

private theorem prefixLoad_ge_two {a : Fin 5 → Fin 4}
    {i j : Fin 4} (hij : i ≠ j) (h : a i.castSucc = a j.castSucc) :
    2 ≤ prefixLoad a (a i.castSucc) := by
  unfold prefixLoad
  have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (s := ({i, j} : Finset (Fin 4)))
    (f := fun k : Fin 4 => if a k.castSucc = a i.castSucc then (1 : ℚ) else 0)
    (fun k _ _ => by split <;> norm_num)
  rw [Finset.sum_pair hij] at hle
  rw [if_pos rfl, if_pos h.symm] at hle
  linarith

private theorem fullLoad_ge_three {a : Fin 5 → Fin 4}
    {i : Fin 4} (h : a i.castSucc = a 4) :
    3 ≤ fullLoad a (a 4) := by
  unfold fullLoad
  have hne : i.castSucc ≠ 4 := by
    intro hc
    have := congrArg Fin.val hc
    simp at this
    omega
  have hsub : ({i.castSucc, 4} : Finset (Fin 5)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (s := ({i.castSucc, 4} : Finset (Fin 5)))
    (f := fun k : Fin 5 => if a k = a 4 then advSize k else 0)
    (fun k _ _ => by
      split
      · fin_cases k <;> simp [advSize]
      · norm_num)
  rw [Finset.sum_pair hne] at hle
  have hi : advSize i.castSucc = 1 := by
    fin_cases i <;> simp [advSize]
  rw [if_pos h, if_pos rfl, hi] at hle
  have h4 : advSize 4 = 2 := by simp [advSize]
  rw [h4] at hle
  linarith

/-- Explicit adversary, 3/2 lower bound in disjunctive form:
for every assignment of the five jobs (in particular every
online rule's assignment), either some machine already has
load at least 2 after the four unit jobs — where the optimum
is 1 — or some machine has final load at least 3 — where the
optimum is 2. -/
theorem adversary_three_halves (a : Fin 5 → Fin 4) :
    (∃ i, 2 ≤ prefixLoad a i) ∨ (∃ i, 3 ≤ fullLoad a i) := by
  by_cases hrep : ∃ i j : Fin 4, i ≠ j ∧ a i.castSucc = a j.castSucc
  · obtain ⟨i, j, hij, h⟩ := hrep
    exact Or.inl ⟨a i.castSucc, prefixLoad_ge_two hij h⟩
  · push Not at hrep
    have hinj : Function.Injective (fun i : Fin 4 => a i.castSucc) := by
      intro i j h
      by_contra hij
      exact hrep i j hij h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj (a 4)
    exact Or.inr ⟨a 4, fullLoad_ge_three hi⟩

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ L : Fin 4 → ℚ, ∃ i, (∑ j, L j) / 4 ≤ L i) ∧
    (∀ a : Fin 5 → Fin 4,
      (∃ i, 2 ≤ prefixLoad a i) ∨ (∃ i, 3 ≤ fullLoad a i)) :=
  ⟨exists_load_ge_quarter, adversary_three_halves⟩

#print axioms exists_load_ge_quarter
#print axioms list_scheduling_criterion
#print axioms adversary_three_halves
#print axioms main_subcase

end MakespanSubcases
