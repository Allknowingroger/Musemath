import Mathlib.Tactic

/-!
# Parallel tetrahedra packing subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`parallel-tetrahedra-densest-packing-18-49`.  These are elementary
subcases only: the regular tetrahedron inscribed in the unit cube
(edge `√2`, volume `1/3`), its difference-body gauge
`max |xᵢ|, (|x|+|y|+|z|)/2` (the cuboctahedron shadow), density and
lattice-density arithmetic, and the catalogue bound arithmetic
`18/49 ≤ δ(T) ≤ 0.367565074`.  They do not prove that `18/49` is
the densest packing density of parallel regular tetrahedra.
-/

namespace TetraPackingSubcases

/-- Points of space as triples. -/
abbrev Pt := ℝ × ℝ × ℝ

/-- Squared distance. -/
def distSq (p q : Pt) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- Vertices of the regular tetrahedron inscribed in the unit cube. -/
def v0 : Pt := (0, 0, 0)
def v1 : Pt := (1, 1, 0)
def v2 : Pt := (1, 0, 1)
def v3 : Pt := (0, 1, 1)

/-- All six edges have squared length `2`: the tetrahedron is regular. -/
theorem edges_regular :
    distSq v0 v1 = 2 ∧ distSq v0 v2 = 2 ∧ distSq v0 v3 = 2 ∧
    distSq v1 v2 = 2 ∧ distSq v1 v3 = 2 ∧ distSq v2 v3 = 2 := by
  norm_num [distSq, v0, v1, v2, v3]

/-- The centroid is the cube centre. -/
theorem centroid_eq :
    ((v0.1 + v1.1 + v2.1 + v3.1) / 4,
     (v0.2.1 + v1.2.1 + v2.2.1 + v3.2.1) / 4,
     (v0.2.2 + v1.2.2 + v2.2.2 + v3.2.2) / 4) = (1 / 2, 1 / 2, 1 / 2) := by
  norm_num [v0, v1, v2, v3]

/-- Every vertex is at squared distance `3/4` from the centre. -/
theorem centre_distSq :
    distSq (1 / 2, 1 / 2, 1 / 2) v0 = 3 / 4 ∧
    distSq (1 / 2, 1 / 2, 1 / 2) v1 = 3 / 4 ∧
    distSq (1 / 2, 1 / 2, 1 / 2) v2 = 3 / 4 ∧
    distSq (1 / 2, 1 / 2, 1 / 2) v3 = 3 / 4 := by
  norm_num [distSq, v0, v1, v2, v3]

/-- Volume of a regular tetrahedron of edge `a`. -/
noncomputable def tetraVol (a : ℝ) : ℝ := a ^ 3 / (6 * Real.sqrt 2)

theorem tetraVol_pos {a : ℝ} (ha : 0 < a) : 0 < tetraVol a := by
  unfold tetraVol
  positivity

/-- Edge `√2` (the cube-inscribed tetrahedron) has volume `1/3`. -/
theorem tetraVol_sqrt_two : tetraVol (Real.sqrt 2) = 1 / 3 := by
  unfold tetraVol
  have h : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  norm_num

/-- Volume scales cubically. -/
theorem tetraVol_smul (lam a : ℝ) :
    tetraVol (lam * a) = lam ^ 3 * tetraVol a := by
  unfold tetraVol
  ring

/-- Difference-body gauge: the cuboctahedron
`{max |xᵢ| ≤ 1, |x|+|y|+|z| ≤ 2}` is its unit ball.  Two parallel
copies of the cube-inscribed tetrahedron, translated by `p` and `q`,
overlap in interior exactly when `gauge (p - q) < 1` in this shadow. -/
noncomputable def gauge (x : Pt) : ℝ :=
  max |x.1| (max |x.2.1| (max |x.2.2| ((|x.1| + |x.2.1| + |x.2.2|) / 2)))

theorem gauge_nonneg (x : Pt) : 0 ≤ gauge x :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem gauge_neg (x : Pt) : gauge (-x.1, -x.2.1, -x.2.2) = gauge x := by
  simp [gauge]

theorem gauge_add_le (x y : Pt) :
    gauge (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) ≤ gauge x + gauge y := by
  unfold gauge
  have h1 : |x.1| ≤ max |x.1| (max |x.2.1| (max |x.2.2|
      ((|x.1| + |x.2.1| + |x.2.2|) / 2))) := le_max_left _ _
  have h2 : |x.2.1| ≤ max |x.1| (max |x.2.1| (max |x.2.2|
      ((|x.1| + |x.2.1| + |x.2.2|) / 2))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : |x.2.2| ≤ max |x.1| (max |x.2.1| (max |x.2.2|
      ((|x.1| + |x.2.1| + |x.2.2|) / 2))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 : (|x.1| + |x.2.1| + |x.2.2|) / 2 ≤ max |x.1| (max |x.2.1|
      (max |x.2.2| ((|x.1| + |x.2.1| + |x.2.2|) / 2))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have g1 : |y.1| ≤ max |y.1| (max |y.2.1| (max |y.2.2|
      ((|y.1| + |y.2.1| + |y.2.2|) / 2))) := le_max_left _ _
  have g2 : |y.2.1| ≤ max |y.1| (max |y.2.1| (max |y.2.2|
      ((|y.1| + |y.2.1| + |y.2.2|) / 2))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have g3 : |y.2.2| ≤ max |y.1| (max |y.2.1| (max |y.2.2|
      ((|y.1| + |y.2.1| + |y.2.2|) / 2))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have g4 : (|y.1| + |y.2.1| + |y.2.2|) / 2 ≤ max |y.1| (max |y.2.1|
      (max |y.2.2| ((|y.1| + |y.2.1| + |y.2.2|) / 2))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  apply max_le
  · exact le_trans (abs_add_le _ _) (add_le_add h1 g1)
  apply max_le
  · exact le_trans (abs_add_le _ _) (add_le_add h2 g2)
  apply max_le
  · exact le_trans (abs_add_le _ _) (add_le_add h3 g3)
  · have := add_le_add h4 g4
    have e1 := abs_add_le x.1 y.1
    have e2 := abs_add_le x.2.1 y.2.1
    have e3 := abs_add_le x.2.2 y.2.2
    linarith

theorem gauge_smul (c : ℝ) (x : Pt) :
    gauge (c * x.1, c * x.2.1, c * x.2.2) = |c| * gauge x := by
  unfold gauge
  rw [abs_mul, abs_mul, abs_mul]
  have hc : (0:ℝ) ≤ |c| := abs_nonneg c
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc,
    mul_max_of_nonneg _ _ hc]
  congr 1
  congr 1
  congr 1
  ring

/-- The difference body (unit gauge ball) is midpoint-convex. -/
theorem midpoint_mem {x y : Pt} (hx : gauge x ≤ 1) (hy : gauge y ≤ 1) :
    gauge ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2) ≤ 1 := by
  have h := gauge_add_le x y
  have h2 : gauge ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2,
      (x.2.2 + y.2.2) / 2)
      = |(1:ℝ) / 2| * gauge (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) := by
    have := gauge_smul (1 / 2 : ℝ) (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
    convert this using 2; ring
  rw [h2]
  norm_num
  linarith

/-- Vertex differences lie in the difference body: gauge at most `1`. -/
theorem vertex_diff_gauge_le :
    gauge (v1.1 - v0.1, v1.2.1 - v0.2.1, v1.2.2 - v0.2.2) ≤ 1 ∧
    gauge (v2.1 - v1.1, v2.2.1 - v1.2.1, v2.2.2 - v1.2.2) ≤ 1 ∧
    gauge (v3.1 - v0.1, v3.2.1 - v0.2.1, v3.2.2 - v0.2.2) ≤ 1 := by
  norm_num [gauge, v0, v1, v2, v3]

/-- Separation in one coordinate by at least `1` prevents overlap. -/
theorem no_overlap_of_coord_sep {p q : Pt} (h : 1 ≤ |p.1 - q.1|) :
    1 ≤ gauge (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) :=
  le_trans h (le_max_left _ _)

/-- Separation in `ℓ¹` by at least `2` prevents overlap. -/
theorem no_overlap_of_l1_sep {p q : Pt}
    (h : 2 ≤ |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|) :
    1 ≤ gauge (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) := by
  unfold gauge
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  linarith

/-- Density of `n` copies of volume `v` in a container of volume `V`. -/
noncomputable def density (n : ℕ) (v V : ℝ) : ℝ := n * v / V

/-- Volume additivity shadow: disjoint copies inside a container have
density at most `1`. -/
theorem density_le_one {n : ℕ} {v V : ℝ} (hV : 0 < V)
    (h : n * v ≤ V) : density n v V ≤ 1 := by
  unfold density
  rw [div_le_one hV]
  exact h

/-- Density is scale invariant. -/
theorem density_scale (n : ℕ) (lam v V : ℝ) (hlam : lam ≠ 0) :
    density n (lam ^ 3 * v) (lam ^ 3 * V) = density n v V := by
  unfold density
  field_simp

/-- Lattice packing density: one tetrahedron per fundamental cell. -/
noncomputable def latticeDensity (v det : ℝ) : ℝ := v / det

/-- The catalogue lower bound `18/49` is volume `1/3` over a cell of
determinant `49/54`. -/
theorem lattice_density_catalogue :
    latticeDensity (1 / 3) (49 / 54) = 18 / 49 := by
  norm_num [latticeDensity]

/-- Smaller cells give larger lattice density. -/
theorem latticeDensity_antitone {v d₁ d₂ : ℝ} (hv : 0 ≤ v)
    (h₁ : 0 < d₁) (h : d₁ ≤ d₂) :
    latticeDensity v d₂ ≤ latticeDensity v d₁ := by
  unfold latticeDensity
  exact div_le_div_of_nonneg_left hv h₁ h

/-- Catalogue bound arithmetic: the window for `δ(T)` is narrow. -/
theorem catalogue_bounds :
    (367 : ℝ) / 1000 < 18 / 49 ∧
    (18 : ℝ) / 49 < 367565074 / 1000000000 ∧
    (367565074 : ℝ) / 1000000000 < 368 / 1000 ∧
    (367565074 : ℝ) / 1000000000 - 18 / 49 < 1 / 4000 := by
  norm_num

/-- Cuboctahedron comparison arithmetic from the catalogue. -/
theorem cuboctahedron_bounds :
    (45 : ℝ) / 49 < 918912684 / 1000000000 ∧
    (918912684 : ℝ) / 1000000000 - 45 / 49 < 1 / 1000 ∧
    (18 : ℝ) / 49 = (1 / 3) / (49 / 54) := by
  norm_num

theorem scale_window :
    (9 : ℝ) / 10 < 49 / 54 ∧ (49 : ℝ) / 54 < 91 / 100 ∧
    (18 : ℝ) / 49 < 3 / 8 ∧ (1 : ℝ) / 3 < 18 / 49 := by
  norm_num

theorem main_subcase :
    distSq v0 v1 = 2 ∧ tetraVol (Real.sqrt 2) = 1 / 3 ∧
    latticeDensity (1 / 3) (49 / 54) = 18 / 49 ∧
    (18 : ℝ) / 49 < 367565074 / 1000000000 ∧
    (∀ x : Pt, 0 ≤ gauge x) := by
  refine ⟨edges_regular.1, tetraVol_sqrt_two, lattice_density_catalogue,
    catalogue_bounds.2.1, gauge_nonneg⟩

#print axioms edges_regular
#print axioms centroid_eq
#print axioms centre_distSq
#print axioms tetraVol_pos
#print axioms tetraVol_sqrt_two
#print axioms tetraVol_smul
#print axioms gauge_nonneg
#print axioms gauge_neg
#print axioms gauge_add_le
#print axioms gauge_smul
#print axioms midpoint_mem
#print axioms vertex_diff_gauge_le
#print axioms no_overlap_of_coord_sep
#print axioms no_overlap_of_l1_sep
#print axioms density_le_one
#print axioms density_scale
#print axioms lattice_density_catalogue
#print axioms latticeDensity_antitone
#print axioms catalogue_bounds
#print axioms cuboctahedron_bounds
#print axioms scale_window
#print axioms main_subcase

end TetraPackingSubcases
