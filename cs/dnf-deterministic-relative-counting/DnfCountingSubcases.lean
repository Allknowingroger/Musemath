import Mathlib.Tactic

/-!
# Deterministic FPTAS for counting DNF solutions — subcases
(explicitly non-progress)

Stated problem: a deterministic fully polynomial-time approximation
scheme for counting the satisfying assignments of a DNF formula,
with relative error.

This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no deterministic approximation
algorithm, running-time bound, or lower bound is given.  What is
proved is the surrounding counting landscape.  A DNF formula is a
finite family of terms, each term identified with its finset of
satisfying assignments; the count is the cardinality of the union.
The union bound, the single-term lower bound, monotonicity, exact
inclusion–exclusion for two terms, exactness for pairwise disjoint
terms, and the coverage identity behind the Karp–Luby estimator
(summing, over all assignments, the number of terms covering it
counts each term once per assignment it contains) are proved.  A
term fixing the values on a set `s` of variables of an `n`-variable
formula has exactly `2 ^ (n - s.card)` satisfying assignments.
Finally, relative approximation is pinned down: the exact count is
a relative approximation at every error parameter, approximation is
monotone in the error parameter, and an estimate of `0` with
relative error `< 1` forces the true count to be `0` — the
rare-event obstruction any relative scheme must overcome.

Genuine attempt (side probes, not formalised, dnf93_search.py):
exact counts and the Karp–Luby relative variance on random DNF
formulae (mean relative variance 0.230–0.353, max 0.436, at
n = 12..20, m = 10..80 terms of width 3–5; union-bound ratio
S/|U| mean 1.705–3.256), truncated inclusion–exclusion
(Bonferroni) relative errors (mean still 0.130–0.332 at order 4),
and the rare-event regime (union-bound satisfying density down to
9.54e-5 at n = 30, m = 100, width 20).  A first pure-Python search
run was killed as too slow and replaced by a vectorised one.  No
deterministic scheme and no lower bound was found.
-/

namespace DnfCountingSubcases

open Finset

variable {Ω ι : Type*} [DecidableEq Ω]

/-- The satisfying assignments of a DNF formula: the union of the
satisfying sets of its terms. -/
def satSet (T : Finset ι) (term : ι → Finset Ω) : Finset Ω :=
  T.biUnion term

/-- The number of satisfying assignments. -/
def count (T : Finset ι) (term : ι → Finset Ω) : ℕ :=
  (satSet T term).card

/-- Union bound: the count is at most the sum of the term counts.
This is the quantity the Karp–Luby estimator normalises by. -/
theorem count_le_sum (T : Finset ι) (term : ι → Finset Ω) :
    count T term ≤ ∑ i ∈ T, (term i).card := by
  unfold count satSet
  exact Finset.card_biUnion_le

/-- Every single term is a lower bound for the count. -/
theorem le_count_of_mem {T : Finset ι} {term : ι → Finset Ω}
    {i : ι} (hi : i ∈ T) : (term i).card ≤ count T term := by
  unfold count satSet
  exact Finset.card_le_card (Finset.subset_biUnion_of_mem term hi)

/-- Adding terms cannot decrease the count. -/
theorem count_mono {T T' : Finset ι} (term : ι → Finset Ω)
    (h : T ⊆ T') : count T term ≤ count T' term := by
  unfold count satSet
  apply Finset.card_le_card
  intro ω hω
  simp only [Finset.mem_biUnion] at hω ⊢
  obtain ⟨i, hi, hωi⟩ := hω
  exact ⟨i, h hi, hωi⟩

/-- Adding one term raises the count by at most that term's count. -/
theorem count_insert_le [DecidableEq ι] (T : Finset ι) (term : ι → Finset Ω) (i : ι) :
    count (insert i T) term ≤ (term i).card + count T term := by
  unfold count satSet
  rw [Finset.biUnion_insert]
  exact Finset.card_union_le _ _

/-- Exact inclusion–exclusion for a two-term formula. -/
theorem count_pair (a b : Finset Ω) :
    (a ∪ b).card + (a ∩ b).card = a.card + b.card :=
  Finset.card_union_add_card_inter a b

/-- For pairwise disjoint terms the union bound is exact. -/
theorem count_eq_sum_of_disjoint {T : Finset ι} {term : ι → Finset Ω}
    (h : (T : Set ι).PairwiseDisjoint term) :
    count T term = ∑ i ∈ T, (term i).card := by
  unfold count satSet
  exact Finset.card_biUnion h

/-- Number of terms covering an assignment. -/
def cover (T : Finset ι) (term : ι → Finset Ω) (ω : Ω) : ℕ :=
  (T.filter (fun i => ω ∈ term i)).card

/-- Coverage identity behind Karp–Luby: summing coverage over all
assignments counts each term once per assignment it contains. -/
theorem sum_cover [Fintype Ω] (T : Finset ι) (term : ι → Finset Ω) :
    ∑ ω, cover T term ω = ∑ i ∈ T, (term i).card := by
  have h : ∀ ω : Ω, cover T term ω
      = ∑ i ∈ T, (if ω ∈ term i then 1 else 0) := by
    intro ω
    unfold cover
    exact Finset.card_filter _ _
  rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext ω
  simp

/-- An assignment is satisfying iff some term covers it. -/
theorem mem_satSet_iff_cover_pos {T : Finset ι} {term : ι → Finset Ω}
    {ω : Ω} : ω ∈ satSet T term ↔ 0 < cover T term ω := by
  unfold satSet cover
  simp [Finset.mem_biUnion, Finset.card_pos, Finset.filter_nonempty_iff]

/-- A term fixing the values on a set `s` of variables of an
`n`-variable formula has exactly `2 ^ (n - s.card)` satisfying
assignments. -/
theorem card_term {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Bool) :
    (univ.filter (fun x : Fin n → Bool => ∀ i ∈ s, x i = f i)).card
      = 2 ^ (n - s.card) := by
  classical
  have e : {x : Fin n → Bool // ∀ i ∈ s, x i = f i}
      ≃ (↥sᶜ → Bool) := {
    toFun := fun (x : {x : Fin n → Bool // ∀ i ∈ s, x i = f i}) (i : ↥sᶜ) => x.1 i.1,
    invFun := fun (g : ↥sᶜ → Bool) => ⟨fun i => if hi : i ∈ s then f i else g ⟨i, by
      simp [Finset.mem_compl, hi]⟩, by
      intro i hi
      simp [hi]⟩,
    left_inv := fun (x : {x : Fin n → Bool // ∀ i ∈ s, x i = f i}) => by
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · simp [hi, x.2 i hi]
      · simp [hi],
    right_inv := fun (g : ↥sᶜ → Bool) => by
      funext i
      simp [Finset.mem_compl.mp i.2] }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- `est` approximates `c` with relative error at most `ε`. -/
def RelApprox (ε c est : ℝ) : Prop :=
  |est - c| ≤ ε * c

/-- The exact count is a relative approximation at every `ε ≥ 0`. -/
theorem relApprox_self {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    RelApprox ε c c := by
  unfold RelApprox
  simp [mul_nonneg hε hc]

/-- Relative approximation is monotone in the error parameter. -/
theorem relApprox_mono {ε ε' c est : ℝ} (h : ε ≤ ε') (hc : 0 ≤ c)
    (happrox : RelApprox ε c est) : RelApprox ε' c est := by
  unfold RelApprox at *
  exact le_trans happrox (by
    exact mul_le_mul_of_nonneg_right h hc)

/-- The rare-event obstruction: an estimate of `0` with relative
error `< 1` forces the true count to be `0`.  A relative scheme
must therefore distinguish "no solutions" from "few solutions". -/
theorem eq_zero_of_relApprox_zero {ε c : ℝ} (hε : ε < 1) (hc : 0 ≤ c)
    (happrox : RelApprox ε c 0) : c = 0 := by
  unfold RelApprox at happrox
  rw [zero_sub, abs_neg, abs_of_nonneg hc] at happrox
  by_contra hc0
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hlt : ε * c < 1 * c := mul_lt_mul_of_pos_right hε hcpos
  simp at hlt
  linarith

/-- Main subcase, explicitly non-progress: the count is sandwiched
between each term count and the sum of term counts, coverage sums
to that same total, and a zero estimate at relative error `< 1`
forces a zero count. -/
theorem main_subcase [Fintype Ω] (T : Finset ι) (term : ι → Finset Ω) (i : ι)
    (hi : i ∈ T) (ε : ℝ) (hε : ε < 1)
    (happrox : RelApprox ε (count T term : ℝ) 0) :
    (term i).card ≤ count T term
      ∧ count T term ≤ ∑ j ∈ T, (term j).card
      ∧ (∑ ω, cover T term ω) = ∑ j ∈ T, (term j).card
      ∧ count T term = 0 := by
  refine ⟨le_count_of_mem hi, count_le_sum T term, sum_cover T term, ?_⟩
  have h := eq_zero_of_relApprox_zero hε
    (by positivity : (0 : ℝ) ≤ count T term) happrox
  exact_mod_cast h

#print axioms count_le_sum
#print axioms le_count_of_mem
#print axioms count_mono
#print axioms count_insert_le
#print axioms count_pair
#print axioms count_eq_sum_of_disjoint
#print axioms sum_cover
#print axioms mem_satSet_iff_cover_pos
#print axioms card_term
#print axioms relApprox_self
#print axioms relApprox_mono
#print axioms eq_zero_of_relApprox_zero
#print axioms main_subcase

end DnfCountingSubcases
