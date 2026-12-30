import Mathlib.Tactic

/-!
# e-deg3-emst-ratio — subcases (explicitly non-progress)

Stated problem (title): degree-3 vs unrestricted Euclidean MST in
all dimensions: ratio between approximately 1.447 and 1.514
(catalogue known: 1.4473177… ≤ ρ ≤ 1.514).  Own explicit
definitions below; not claimed as a proof of the posed target.
The all-dimension ratio is untouched; only elementary shadows are
formalised: restricting the feasible set cannot lower the optimum,
ratio arithmetic, tree degree-sequence counting (a leaf exists,
few vertices can have degree at least four), the abstract star
metric lower bound showing why Euclidean geometry is essential,
the unit-spoke chord/dot-product relation, a centre-plus-square
example, and catalogue-constant arithmetic.

Genuine attempt (side probe, emst129_search.py, not formalised):
exact degree-≤3 MST by Prüfer enumeration for n = 7, 8 random
points in dimensions 2, 3, 5, 10 gave mean ratios at most 1.0026
and maxima at most 1.0215; centre-plus-ring ratios were 1.1036
(m = 4), 1.0702 (m = 5) and 1.0000 (m = 6, 7, 8).  The abstract
star metric (spokes 1, leaf–leaf 2) gives ratios 1.25, 1.4, 1.5,
1.5714 for m = 4, 5, 6, 7 leaves, exceeding the Euclidean window,
so angular geometry is essential.  No improved upper bound and
no lower-bound family found.
-/

namespace Deg3EmstSubcases

/-- Restricting to a nonempty subset of feasible weights (the
degree-≤3 trees inside all trees) cannot lower the minimum. -/
theorem min_subset_ge {S T : Finset ℝ} (hT : T.Nonempty) (hsub : T ⊆ S) :
    S.min' (hT.mono hsub) ≤ T.min' hT :=
  Finset.min'_le S _ (hsub (Finset.min'_mem T hT))

/-- The degree-3 optimum is at least the unrestricted optimum,
so their ratio is at least one. -/
theorem one_le_ratio {opt deg3 : ℝ} (hopt : 0 < opt) (hle : opt ≤ deg3) :
    1 ≤ deg3 / opt := by
  rw [le_div_iff₀ hopt]; simpa using hle

/-- A bound `deg3 ≤ C * opt` is exactly a ratio bound. -/
theorem ratio_le_of_le {opt deg3 C : ℝ} (hopt : 0 < opt)
    (h : deg3 ≤ C * opt) : deg3 / opt ≤ C := by
  rw [div_le_iff₀ hopt]; linarith [h]

/-- Conversely a ratio bound gives the multiplicative bound. -/
theorem le_of_ratio_le {opt deg3 C : ℝ} (hopt : 0 < opt)
    (h : deg3 / opt ≤ C) : deg3 ≤ C * opt := by
  rw [div_le_iff₀ hopt] at h; linarith [h]

/-- Tree degree sequences: if the degrees of `n ≥ 1` vertices sum
to `2n - 2`, some vertex has degree at most one (a leaf exists
in any tree with at least two vertices, given minimum degree 1). -/
theorem exists_degree_le_one {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (hsum : ∑ i, d i = 2 * n - 2) : ∃ i, d i ≤ 1 := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hge : ∑ _i : Fin n, 2 ≤ ∑ i, d i :=
    Finset.sum_le_sum fun i _ => h i
  simp at hge
  omega

/-- With minimum degree at least one, that vertex is a leaf. -/
theorem exists_leaf {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hsum : ∑ i, d i = 2 * n - 2) (hmin : ∀ i, 1 ≤ d i) :
    ∃ i, d i = 1 := by
  obtain ⟨i, hi⟩ := exists_degree_le_one (by omega) d hsum
  exact ⟨i, le_antisymm hi (hmin i)⟩

/-- Few vertices can be high-degree: in a tree, four times the
number of vertices of degree at least four is at most `2n - 2`.
These are exactly the vertices a degree-3 restriction must fix. -/
theorem four_mul_card_high_degree_le {n : ℕ} (d : Fin n → ℕ)
    (hsum : ∑ i, d i = 2 * n - 2) :
    4 * (Finset.univ.filter (fun i => 4 ≤ d i)).card ≤ 2 * n - 2 := by
  calc 4 * (Finset.univ.filter (fun i => 4 ≤ d i)).card
      = ∑ _i ∈ Finset.univ.filter (fun i => 4 ≤ d i), 4 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 4 ≤ d i), d i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => Nat.zero_le _)
    _ = 2 * n - 2 := hsum

/-- A star with `m` unit spokes costs `m`, and its centre violates
the degree-3 bound exactly when `m > 3`. -/
theorem star_cost_and_degree (m : ℕ) :
    (∑ _i : Fin m, (1 : ℝ)) = m ∧ (3 < m ↔ ¬ m ≤ 3) := by
  constructor
  · simp
  · omega

/-- Abstract star metric lower bound: a spanning tree on a centre
plus `m ≥ 3` leaves has `m` edges; if the centre has degree at
most three then at least `m - 3` edges are leaf–leaf edges.  With
spokes of length 1 and leaf–leaf edges of length 2 the cost is at
least `2m - 3`.  This exceeds the Euclidean window for large `m`,
so the Euclidean angular restriction is essential. -/
theorem abstract_star_lower {m a b : ℕ} (hm : 3 ≤ m) (hab : a + b = m)
    (hb : m - 3 ≤ b) (cost : ℝ) (hcost : (a : ℝ) * 1 + b * 2 ≤ cost) :
    2 * m - 3 ≤ cost := by
  have hb' : (m : ℝ) - 3 ≤ b := by
    have h3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
      rw [Nat.cast_sub hm]; norm_num
    rw [← h3]; exact_mod_cast hb
  have hab' : (a : ℝ) + b = m := by exact_mod_cast hab
  linarith

/-- Ratio form of the abstract star bound. -/
theorem abstract_star_ratio {m : ℕ} (hm : 3 ≤ m) (cost : ℝ)
    (hcost : 2 * m - 3 ≤ cost) : 2 - 3 / (m : ℝ) ≤ cost / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [le_div_iff₀ hmpos]
  field_simp
  linarith [hcost]

/-- Unit spokes: if two leaves at unit distance from the centre
are at distance at least one from each other, the angle between
the spokes has cosine (dot product) at most `1 / 2`, i.e. at
least 60 degrees.  This angular separation is what limits how
many long spokes an Euclidean MST can have.  Stated via the
identity `chord² = 2 - 2 * dot` for unit vectors. -/
theorem dot_le_half_of_chord_ge_one {dot chord : ℝ}
    (h : chord ^ 2 = 2 - 2 * dot) (hchord : 1 ≤ chord) :
    dot ≤ 1 / 2 := by
  have : (1 : ℝ) ≤ chord ^ 2 := by nlinarith [hchord]
  linarith

/-- Conversely, dot product at most `1 / 2` makes the chord at
least one, so replacing a unit spoke by such a chord costs at
least as much as the spoke. -/
theorem one_le_chord_of_dot_le_half {dot chord : ℝ}
    (h : chord ^ 2 = 2 - 2 * dot) (hdot : dot ≤ 1 / 2) (hpos : 0 ≤ chord) :
    1 ≤ chord := by
  by_contra hc
  have hc : chord < 1 := lt_of_not_ge hc
  have : chord ^ 2 < 1 := by nlinarith [hc, hpos]
  linarith

/-- Replacement cost: swapping a unit spoke for a chord of length
`c` changes the tree cost by exactly `c - 1`. -/
theorem replacement_extra (base c : ℝ) : (base - 1 + c) - base = c - 1 := by
  ring

/-- Centre plus square example: the unrestricted MST is the
4-spoke star of cost 4; a degree-≤3 tree costs `3 + √2`
(three spokes and one side of the square), ratio `(3 + √2) / 4`,
between 1.10 and 1.11. -/
theorem centre_square_ratio :
    (110 / 100 : ℝ) < (3 + Real.sqrt 2) / 4 ∧ (3 + Real.sqrt 2) / 4 < 111 / 100 := by
  have h1 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Catalogue-constant arithmetic: the stated window
`1.4473177… ≤ ρ ≤ 1.514` has width below `0.067`, and both ends
exceed the centre-plus-square ratio above, so that example is far
from extremal. -/
theorem constants_window :
    (14473177 / 10000000 : ℝ) < (1514 / 1000 : ℝ) ∧
      (1514 / 1000 : ℝ) - 14473177 / 10000000 < 67 / 1000 ∧
      (111 / 100 : ℝ) < 14473177 / 10000000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Combined subcase statement. -/
theorem main_subcase {opt deg3 : ℝ} (hopt : 0 < opt) (hle : opt ≤ deg3)
    {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hsum : ∑ i, d i = 2 * n - 2) (hmin : ∀ i, 1 ≤ d i) :
    1 ≤ deg3 / opt ∧ (∃ i, d i = 1) ∧
      4 * (Finset.univ.filter (fun i => 4 ≤ d i)).card ≤ 2 * n - 2 ∧
      (14473177 / 10000000 : ℝ) < (1514 / 1000 : ℝ) :=
  ⟨one_le_ratio hopt hle, exists_leaf hn d hsum hmin,
    four_mul_card_high_degree_le d hsum, constants_window.1⟩

#print axioms min_subset_ge
#print axioms one_le_ratio
#print axioms ratio_le_of_le
#print axioms le_of_ratio_le
#print axioms exists_degree_le_one
#print axioms exists_leaf
#print axioms four_mul_card_high_degree_le
#print axioms star_cost_and_degree
#print axioms abstract_star_lower
#print axioms abstract_star_ratio
#print axioms dot_le_half_of_chord_ge_one
#print axioms one_le_chord_of_dot_le_half
#print axioms replacement_extra
#print axioms centre_square_ratio
#print axioms constants_window
#print axioms main_subcase

end Deg3EmstSubcases
