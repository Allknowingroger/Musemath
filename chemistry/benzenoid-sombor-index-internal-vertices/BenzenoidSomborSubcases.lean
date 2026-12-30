import Mathlib.Tactic

/-!
Non-progress subcases for `benzenoid-sombor-index-internal-vertices`
(Left to Solve chemistry iteration 17, entry 607).

Own explicit definitions: a benzenoid count shadow with `h`
hexagons, `ni` internal vertices, and edge counts `e22`, `e23`,
`e33` by endpoint degrees; the Sombor index is
`∑ sqrt (d u ^ 2 + d v ^ 2)` over edges, which for degrees 2 and 3
is `2 * sqrt 2 * e22 + sqrt 13 * e23 + 3 * sqrt 2 * e33`.
This does **not** claim the posed problem (whether packing
hexagons more tightly always lowers the Sombor index, equivalently
whether the smallest Sombor index is reached only by systems with
the largest number of internal vertices; catalogue metadata: a
computer check of all benzenoid systems with at most 9 hexagons,
6505 systems for 9 hexagons), which is untouched.  The counting
identities below are proved from the stated count equations, not
from a formalised benzenoid graph.
-/

namespace BenzenoidSomborSubcases

/-- Sombor index from edge counts by endpoint degrees 2 and 3. -/
noncomputable def sombor (e22 e23 e33 : ℝ) : ℝ :=
  2 * Real.sqrt 2 * e22 + Real.sqrt 13 * e23 + 3 * Real.sqrt 2 * e33

theorem edge_weight_22 : Real.sqrt ((2 : ℝ) ^ 2 + 2 ^ 2) = 2 * Real.sqrt 2 := by
  have h : (2 : ℝ) ^ 2 + 2 ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h, Real.sqrt_sq (by positivity)]

theorem edge_weight_23 : Real.sqrt ((2 : ℝ) ^ 2 + 3 ^ 2) = Real.sqrt 13 := by
  norm_num

theorem edge_weight_33 : Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) = 3 * Real.sqrt 2 := by
  have h : (3 : ℝ) ^ 2 + 3 ^ 2 = (3 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-- Counting shadow: `h` hexagons, `ni` internal vertices.
Vertex counts are `n2 = 2h + 4 - ni` of degree 2 and
`n3 = 2h - 2` of degree 3; edges `m = 5h + 1 - ni`.  The three
equations are edge count and the two degree-incidence counts. -/
structure Counts where
  h : ℝ
  ni : ℝ
  e22 : ℝ
  e23 : ℝ
  e33 : ℝ
  edge_count : e22 + e23 + e33 = 5 * h + 1 - ni
  deg2_count : 2 * e22 + e23 = 2 * (2 * h + 4 - ni)
  deg3_count : e23 + 2 * e33 = 3 * (2 * h - 2)

theorem e23_formula (c : Counts) : c.e23 = 6 * c.h - 6 - 2 * c.e33 := by
  have := c.deg3_count; linarith

theorem e22_formula (c : Counts) : c.e22 = -c.h + 7 - c.ni + c.e33 := by
  have h1 := c.edge_count
  have h2 := e23_formula c
  linarith

theorem vertex_count (c : Counts) :
    (2 * c.h + 4 - c.ni) + (2 * c.h - 2) = 4 * c.h + 2 - c.ni := by ring

theorem shared_edges (c : Counts) :
    6 * c.h - (5 * c.h + 1 - c.ni) = c.h + c.ni - 1 := by ring

/-- The `e33` coefficient in the Sombor formula is negative:
`5 * sqrt 2 < 2 * sqrt 13` since `50 < 52`. -/
theorem coeff_e33_neg : 5 * Real.sqrt 2 - 2 * Real.sqrt 13 < 0 := by
  have h1 : 5 * Real.sqrt 2 = Real.sqrt 50 := by
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : 2 * Real.sqrt 13 = Real.sqrt 52 := by
    rw [show (52 : ℝ) = 2 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) < 52)
  linarith

/-- The internal-vertex coefficient, at fixed boundary excess `u`
below, is also negative: `3 * sqrt 2 < 2 * sqrt 13` since
`18 < 52`. -/
theorem coeff_ni_neg : 3 * Real.sqrt 2 - 2 * Real.sqrt 13 < 0 := by
  have h1 : 3 * Real.sqrt 2 = Real.sqrt 18 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : 2 * Real.sqrt 13 = Real.sqrt 52 := by
    rw [show (52 : ℝ) = 2 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 18) (by norm_num : (18 : ℝ) < 52)
  linarith

theorem sombor_formula (c : Counts) :
    sombor c.e22 c.e23 c.e33
      = (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * c.h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * c.ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * c.e33 := by
  unfold sombor
  rw [e22_formula c, e23_formula c]
  ring

/-- Writing `e33 = (h + ni - 1) + u`, where `h + ni - 1` is the
number of edges shared by two hexagons and `u` is the boundary
excess of `(3,3)` edges, the Sombor index is affine in `ni` and
`u` with both coefficients negative. -/
theorem sombor_formula_u (c : Counts) (u : ℝ)
    (hu : c.e33 = c.h + c.ni - 1 + u) :
    sombor c.e22 c.e23 c.e33
      = (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * c.h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * c.ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (c.h + c.ni - 1 + u) := by
  rw [sombor_formula c, hu]

/-- At fixed `h` and `ni`, more `(3,3)` edges strictly lower the
Sombor index. -/
theorem sombor_antitone_e33 {h ni e33 e33' : ℝ} (hlt : e33 < e33') :
    (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * e33'
      < (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * e33 := by
  have hc := coeff_e33_neg
  nlinarith [mul_lt_mul_of_neg_left hlt hc]

/-- At fixed `h` and `e33`, more internal vertices strictly lower
the Sombor index. -/
theorem sombor_antitone_ni {h ni ni' e33 : ℝ} (hlt : ni < ni') :
    (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni'
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * e33
      < (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * e33 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  nlinarith [mul_lt_mul_of_pos_left hlt hs]

/-- Bounds on `e33` from nonnegativity of the other edge counts:
`h + ni - 7 ≤ e33 ≤ 3h - 3`, so the boundary excess satisfies
`u ≤ 2h - 2 - ni`. -/
theorem e33_bounds (c : Counts) (h22 : 0 ≤ c.e22) (h23 : 0 ≤ c.e23) :
    c.h + c.ni - 7 ≤ c.e33 ∧ c.e33 ≤ 3 * c.h - 3 := by
  have h1 := e22_formula c
  have h2 := e23_formula c
  constructor <;> linarith

theorem u_bound (c : Counts) (u : ℝ) (hu : c.e33 = c.h + c.ni - 1 + u)
    (h23 : 0 ≤ c.e23) : u ≤ 2 * c.h - 2 - c.ni := by
  have h2 := e23_formula c
  linarith

/-- Internal vertices are among the degree-3 vertices, and
degree-2 vertices are nonnegative in count: `ni ≤ 2h - 2` is the
binding bound when the boundary degree-3 count is nonnegative. -/
theorem ni_bounds {h ni : ℝ} (ht : 0 ≤ 2 * h - 2 - ni)
    (_hn2 : 0 ≤ 2 * h + 4 - ni) : ni ≤ 2 * h - 2 ∧ ni ≤ 2 * h + 4 := by
  constructor <;> linarith

/-- Key comparison: the boundary-excess coefficient is so small
that losing at most 20 units of `u` per extra internal vertex
still strictly lowers the Sombor index.  The arithmetic heart is
`38 * sqrt 13 < 97 * sqrt 2`, since `38^2 * 13 = 18772` and
`97^2 * 2 = 18818`. -/
theorem coeff_comparison :
    20 * (2 * Real.sqrt 13 - 5 * Real.sqrt 2)
      < 2 * Real.sqrt 13 - 3 * Real.sqrt 2 := by
  have h : 38 * Real.sqrt 13 < 97 * Real.sqrt 2 := by
    have h1 : 38 * Real.sqrt 13 = Real.sqrt (38 ^ 2 * 13) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2 : 97 * Real.sqrt 2 = Real.sqrt (97 ^ 2 * 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1, h2]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  linarith

/-- Conditional monotonicity shadow: at fixed `h`, if `ni` rises
by `d > 0` and the boundary excess `u` falls by at most `20 * d`,
the Sombor index strictly falls. -/
theorem sombor_decreases_of_u_drop_le {h ni ni' u u' : ℝ}
    (hd : ni < ni') (hu : u - u' ≤ 20 * (ni' - ni)) :
    (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni'
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (h + ni' - 1 + u')
      < (6 * Real.sqrt 13 - 2 * Real.sqrt 2) * h
        + (14 * Real.sqrt 2 - 6 * Real.sqrt 13)
        - 2 * Real.sqrt 2 * ni
        + (5 * Real.sqrt 2 - 2 * Real.sqrt 13) * (h + ni - 1 + u) := by
  have hc := coeff_comparison
  have hd' : (0 : ℝ) < ni' - ni := by linarith
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 13 - 5 * Real.sqrt 2 := by
    have := coeff_e33_neg; linarith
  have h1 : (2 * Real.sqrt 13 - 5 * Real.sqrt 2) * (u - u')
      ≤ (2 * Real.sqrt 13 - 5 * Real.sqrt 2) * (20 * (ni' - ni)) :=
    mul_le_mul_of_nonneg_left hu hpos
  have h2 : (0 : ℝ) < (ni' - ni) *
      ((2 * Real.sqrt 13 - 3 * Real.sqrt 2)
        - 20 * (2 * Real.sqrt 13 - 5 * Real.sqrt 2)) :=
    mul_pos hd' (by linarith)
  nlinarith [h1, h2]

theorem benzene_sombor : sombor 6 0 0 = 12 * Real.sqrt 2 := by
  unfold sombor; ring

theorem naphthalene_sombor : sombor 6 4 1 = 15 * Real.sqrt 2 + 4 * Real.sqrt 13 := by
  unfold sombor; ring

theorem sqrt_two_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_thirteen_bounds :
    3.605 < Real.sqrt 13 ∧ Real.sqrt 13 < 3.606 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Scale arithmetic from the enumeration shadow: 6505 benzenoid
systems at `h = 9` and 30086 at `h = 10` in the search, with
maximum internal-vertex counts 8 and 10 respectively. -/
theorem scale_window :
    (6505 : ℕ) < 30086 ∧ 8 ≤ 2 * 9 - 2 ∧ 10 ≤ 2 * 10 - 2
      ∧ (5 * 9 + 1 - 8 : ℕ) = 38 ∧ (5 * 10 + 1 - 10 : ℕ) = 41 := by
  norm_num

theorem main_subcase :
    Real.sqrt ((2 : ℝ) ^ 2 + 2 ^ 2) = 2 * Real.sqrt 2
      ∧ 5 * Real.sqrt 2 - 2 * Real.sqrt 13 < 0
      ∧ sombor 6 0 0 = 12 * Real.sqrt 2
      ∧ (6505 : ℕ) < 30086 := by
  exact ⟨edge_weight_22, coeff_e33_neg, benzene_sombor, by norm_num⟩

#print axioms edge_weight_22
#print axioms edge_weight_23
#print axioms edge_weight_33
#print axioms e23_formula
#print axioms e22_formula
#print axioms vertex_count
#print axioms shared_edges
#print axioms coeff_e33_neg
#print axioms coeff_ni_neg
#print axioms sombor_formula
#print axioms sombor_formula_u
#print axioms sombor_antitone_e33
#print axioms sombor_antitone_ni
#print axioms e33_bounds
#print axioms u_bound
#print axioms ni_bounds
#print axioms coeff_comparison
#print axioms sombor_decreases_of_u_drop_le
#print axioms benzene_sombor
#print axioms naphthalene_sombor
#print axioms sqrt_two_bounds
#print axioms sqrt_thirteen_bounds
#print axioms scale_window
#print axioms main_subcase

end BenzenoidSomborSubcases
