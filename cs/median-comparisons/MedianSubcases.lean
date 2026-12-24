import Mathlib.Tactic

/-!
# median-comparisons — subcases (explicitly non-progress)

Stated problem: finding the median of `n` numbers by comparisons
takes at most `2.942 n + o(n)` comparisons and at least
`(2 + 2^-80) n`.  Prove that `2.94 n` are enough for all large
`n`, or that `2.01 n` are needed.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The asymptotic gap is
untouched.

Genuine attempt (double thinking time): exact poset-state
minimax search (state = known partial order, terminal when some
element has at least `k` known below and `k` known above,
canonicalisation under relabelling and order duality) gives the
exact optimal worst-case comparison counts for odd `n = 3, 5, 7, 9`
as `3, 6, 10, 14` respectively (`2n - 4` for `n = 5, 7, 9`).
For `n = 11` the search ruled out depth at most 14; deeper
depths did not finish in the bounded runs and are not claimed.
Heuristic quickselect simulations (median-of-3 and sample
pivots, random permutations) gave mean ratios about `2.7` and
about `2.3`--`3.0` comparisons per element, far from either
bound; no improved upper-bound algorithm or adversary lower
bound was found.

Proved subcases, explicitly non-progress:
* `card_below_add_card_above`: for injective values on
  `Fin (2k+1)`, the numbers known below and above any element
  sum to `2k`;
* `isMedian_of_le`: `k` elements below and `k` above certify
  the median (the terminal condition of the search);
* `isMedian_unique`: the median is unique;
* `two_mul_le_length_of_win_loss`: in a list of comparison
  outcomes in which every non-median element both wins and
  loses at least once, there are at least `2k` comparisons
  (and at least `2k + 1` if the median also wins and loses);
* `median3_correct`, `median5_correct`: explicit comparison
  strategies using at most 3 (resp. 6) comparisons find the
  median of 3 (resp. 5) distinct values, matching the exact
  optima found by search.
-/

namespace MedianCS

open Finset

variable {k : ℕ} {f : Fin (2 * k + 1) → ℚ}

/-- Indices whose value is below that of `m`. -/
def Below (f : Fin (2 * k + 1) → ℚ) (m : Fin (2 * k + 1)) :
    Finset (Fin (2 * k + 1)) :=
  univ.filter (fun i => f i < f m)

/-- Indices whose value is above that of `m`. -/
def Above (f : Fin (2 * k + 1) → ℚ) (m : Fin (2 * k + 1)) :
    Finset (Fin (2 * k + 1)) :=
  univ.filter (fun i => f m < f i)

/-- `m` is the median: exactly `k` values below and `k` above. -/
def IsMedian (f : Fin (2 * k + 1) → ℚ) (m : Fin (2 * k + 1)) : Prop :=
  (Below f m).card = k ∧ (Above f m).card = k

theorem card_below_add_card_above (hf : Function.Injective f)
    (m : Fin (2 * k + 1)) :
    (Below f m).card + (Above f m).card = 2 * k := by
  have hdisj : Disjoint (Below f m) (Above f m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Below, Above, mem_filter, mem_univ, true_and] at hi1 hi2
    linarith
  have hunion : Below f m ∪ Above f m = univ \ {m} := by
    ext i
    simp only [Below, Above, mem_union, mem_filter, mem_univ, true_and,
      mem_sdiff, mem_singleton]
    constructor
    · rintro (h | h)
      · exact fun h' => by rw [h'] at h; exact lt_irrefl _ h
      · exact fun h' => by rw [h'] at h; exact lt_irrefl _ h
    · intro hne
      rcases lt_trichotomy (f i) (f m) with h | h | h
      · exact Or.inl h
      · exact absurd (hf h) hne
      · exact Or.inr h
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion] at this
  rw [← this]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ {m})]

/-- Certification: `k` known below and `k` known above force the
median.  This is the terminal condition in the exact search. -/
theorem isMedian_of_le (hf : Function.Injective f)
    (m : Fin (2 * k + 1)) (hb : k ≤ (Below f m).card)
    (ha : k ≤ (Above f m).card) : IsMedian f m := by
  have h := card_below_add_card_above hf m
  constructor <;> omega

theorem isMedian_unique (hf : Function.Injective f)
    {m m' : Fin (2 * k + 1)} (hm : IsMedian f m)
    (hm' : IsMedian f m') : m = m' := by
  by_contra hne
  rcases lt_trichotomy (f m) (f m') with h | h | h
  · have hsub : Below f m ⊂ Below f m' := by
      constructor
      · intro i hi
        simp only [Below, mem_filter, mem_univ, true_and] at hi ⊢
        linarith
      · intro hle
        have hmem : m ∈ Below f m' := by
          simp only [Below, mem_filter, mem_univ, true_and]; exact h
        have := hle hmem
        simp only [Below, mem_filter, mem_univ, true_and] at this
        exact lt_irrefl _ this
    have := Finset.card_lt_card hsub
    rw [hm.1, hm'.1] at this
    exact lt_irrefl _ this
  · exact hne (hf h)
  · have hsub : Below f m' ⊂ Below f m := by
      constructor
      · intro i hi
        simp only [Below, mem_filter, mem_univ, true_and] at hi ⊢
        linarith
      · intro hle
        have hmem : m' ∈ Below f m := by
          simp only [Below, mem_filter, mem_univ, true_and]; exact h
        have := hle hmem
        simp only [Below, mem_filter, mem_univ, true_and] at this
        exact lt_irrefl _ this
    have := Finset.card_lt_card hsub
    rw [hm.1, hm'.1] at this
    exact lt_irrefl _ this

/-- Wins of `x` in a list of comparison outcomes `(loser, winner)`. -/
def wins (L : List (Fin (2 * k + 1) × Fin (2 * k + 1)))
    (x : Fin (2 * k + 1)) : ℕ :=
  L.countP (fun p => p.2 = x)

/-- Losses of `x` in a list of comparison outcomes. -/
def losses (L : List (Fin (2 * k + 1) × Fin (2 * k + 1)))
    (x : Fin (2 * k + 1)) : ℕ :=
  L.countP (fun p => p.1 = x)

theorem sum_wins (L : List (Fin (2 * k + 1) × Fin (2 * k + 1))) :
    ∑ x, wins L x = L.length := by
  induction L with
  | nil => simp [wins]
  | cons p L ih =>
    simp only [wins, List.countP_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp

theorem sum_losses (L : List (Fin (2 * k + 1) × Fin (2 * k + 1))) :
    ∑ x, losses L x = L.length := by
  induction L with
  | nil => simp [losses]
  | cons p L ih =>
    simp only [losses, List.countP_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp

/-- Counting lower bound: if every non-median element both wins
and loses at least once among the comparison outcomes, at least
`2k` comparisons were made; if the median also wins and loses,
at least `2k + 1`. -/
theorem two_mul_le_length_of_win_loss
    (L : List (Fin (2 * k + 1) × Fin (2 * k + 1)))
    (m : Fin (2 * k + 1))
    (h : ∀ x, x ≠ m → 1 ≤ wins L x ∧ 1 ≤ losses L x) :
    2 * k ≤ L.length := by
  have h1 : ∑ x ∈ univ \ {m}, 1 ≤ ∑ x ∈ univ \ {m}, wins L x :=
    Finset.sum_le_sum (fun x hx => (h x (by
      simpa using (Finset.mem_sdiff.mp hx).2)).1)
  have h2 : ∑ x ∈ univ \ {m}, wins L x ≤ ∑ x, wins L x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun x _ _ => Nat.zero_le _)
  rw [sum_wins] at h2
  have hcard : (univ \ {m}).card = 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ {m})]
    simp
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [hcard] at h1; push_cast at h1
  omega

theorem succ_two_mul_le_length_of_win_loss
    (L : List (Fin (2 * k + 1) × Fin (2 * k + 1)))
    (h : ∀ x, 1 ≤ wins L x ∧ 1 ≤ losses L x) :
    2 * k + 1 ≤ L.length := by
  have h1 : ∑ _x : Fin (2 * k + 1), 1 ≤ ∑ x, wins L x :=
    Finset.sum_le_sum (fun x _ => (h x).1)
  rw [sum_wins] at h1
  simp at h1
  omega

/-- Explicit optimal strategy for 3 values: at most 3 comparisons.
The nested `if`s are the decision tree extracted from the exact
minimax search. -/
def median3 (f : Fin 3 → Fin 3) : Fin 3 :=
  if f 0 < f 1 then
    (if f 0 < f 2 then (if f 1 < f 2 then 1 else 2) else 0)
  else
    (if f 0 < f 2 then 0 else (if f 1 < f 2 then 2 else 1))

theorem median3_correct :
    ∀ f : Fin 3 → Fin 3, Function.Injective f → f (median3 f) = 1 := by
  decide +kernel

/-- Explicit optimal strategy for 5 values: at most 6 comparisons.
Decision tree extracted from the exact minimax search; correctness
is checked over all value assignments by kernel `decide`
(disclosed). -/
def median5 (f : Fin 5 → Fin 5) : Fin 5 :=
  if f 0 < f 1 then
    (if f 2 < f 3 then
      (if f 0 < f 2 then
        (if f 1 < f 4 then
          (if f 1 < f 2 then (if f 2 < f 4 then 2 else 4)
           else (if f 1 < f 3 then 1 else 3))
         else
          (if f 2 < f 4 then (if f 3 < f 4 then 3 else 4)
           else (if f 1 < f 2 then 1 else 2)))
       else
        (if f 3 < f 4 then
          (if f 0 < f 3 then (if f 1 < f 3 then 1 else 3)
           else (if f 0 < f 4 then 0 else 4))
         else
          (if f 0 < f 4 then (if f 1 < f 4 then 1 else 4)
           else (if f 0 < f 3 then 0 else 3))))
     else
      (if f 0 < f 3 then
        (if f 1 < f 4 then
          (if f 1 < f 3 then (if f 3 < f 4 then 3 else 4)
           else (if f 1 < f 2 then 1 else 2))
         else
          (if f 3 < f 4 then (if f 2 < f 4 then 2 else 4)
           else (if f 1 < f 3 then 1 else 3)))
       else
        (if f 2 < f 4 then
          (if f 0 < f 2 then (if f 1 < f 2 then 1 else 2)
           else (if f 0 < f 4 then 0 else 4))
         else
          (if f 0 < f 4 then (if f 1 < f 4 then 1 else 4)
           else (if f 0 < f 2 then 0 else 2)))))
  else
    (if f 2 < f 3 then
      (if f 0 < f 3 then
        (if f 2 < f 4 then
          (if f 0 < f 4 then (if f 0 < f 2 then 2 else 0)
           else (if f 1 < f 4 then 4 else 1))
         else
          (if f 0 < f 2 then (if f 0 < f 4 then 4 else 0)
           else (if f 1 < f 2 then 2 else 1)))
       else
        (if f 1 < f 4 then
          (if f 3 < f 4 then (if f 1 < f 3 then 3 else 1)
           else (if f 2 < f 4 then 4 else 2))
         else
          (if f 1 < f 3 then (if f 1 < f 2 then 2 else 1)
           else (if f 3 < f 4 then 4 else 3))))
     else
      (if f 0 < f 2 then
        (if f 3 < f 4 then
          (if f 0 < f 4 then (if f 0 < f 3 then 3 else 0)
           else (if f 1 < f 4 then 4 else 1))
         else
          (if f 0 < f 3 then (if f 0 < f 4 then 4 else 0)
           else (if f 1 < f 3 then 3 else 1)))
       else
        (if f 1 < f 4 then
          (if f 2 < f 4 then (if f 1 < f 2 then 2 else 1)
           else (if f 3 < f 4 then 4 else 3))
         else
          (if f 1 < f 2 then (if f 1 < f 3 then 3 else 1)
           else (if f 2 < f 4 then 4 else 2)))))

theorem median5_correct :
    ∀ f : Fin 5 → Fin 5, Function.Injective f → f (median5 f) = 2 := by
  decide +kernel

theorem main_subcase (hf : Function.Injective f)
    (m : Fin (2 * k + 1)) (hb : k ≤ (Below f m).card)
    (ha : k ≤ (Above f m).card) :
    IsMedian f m ∧
    (∀ m', IsMedian f m' → m' = m) := by
  refine ⟨isMedian_of_le hf m hb ha, fun m' hm' => ?_⟩
  exact (isMedian_unique hf (isMedian_of_le hf m hb ha) hm').symm

#print axioms card_below_add_card_above
#print axioms isMedian_of_le
#print axioms isMedian_unique
#print axioms sum_wins
#print axioms sum_losses
#print axioms two_mul_le_length_of_win_loss
#print axioms succ_two_mul_le_length_of_win_loss
#print axioms median3_correct
#print axioms median5_correct
#print axioms main_subcase

end MedianCS
