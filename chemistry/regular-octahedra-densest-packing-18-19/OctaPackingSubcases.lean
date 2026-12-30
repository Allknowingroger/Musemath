import Mathlib.Tactic

/-!
# Regular octahedra packing subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`regular-octahedra-densest-packing-18-19`.  These are elementary
subcases only: the regular octahedron `{|x| + |y| + |z| ≤ 1}` (the
unit `ℓ¹` ball), its gauge, volume and density arithmetic, the
separation criterion for translated copies, and the catalogue
arithmetic around `18/19`.  They do not prove that `18/19` is the
greatest density of a packing of regular octahedra.
-/

namespace OctaPackingSubcases

/-- Points of space as triples. -/
abbrev Pt := ℝ × ℝ × ℝ

/-- The `ℓ¹` gauge of the unit octahedron. -/
def gauge (x : Pt) : ℝ := |x.1| + |x.2.1| + |x.2.2|

/-- Squared distance. -/
def distSq (p q : Pt) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- The six vertices of the unit octahedron. -/
def vx : Pt := (1, 0, 0)
def vx' : Pt := (-1, 0, 0)
def vy : Pt := (0, 1, 0)
def vy' : Pt := (0, -1, 0)
def vz : Pt := (0, 0, 1)
def vz' : Pt := (0, 0, -1)

theorem gauge_nonneg (x : Pt) : 0 ≤ gauge x := by
  unfold gauge; positivity

theorem gauge_eq_zero {x : Pt} : gauge x = 0 ↔ x = (0, 0, 0) := by
  unfold gauge
  constructor
  · intro h
    have h1 : |x.1| = 0 := by
      have := abs_nonneg x.2.1; have := abs_nonneg x.2.2; linarith [abs_nonneg x.1]
    have h2 : |x.2.1| = 0 := by
      have := abs_nonneg x.1; have := abs_nonneg x.2.2; linarith [abs_nonneg x.2.1]
    have h3 : |x.2.2| = 0 := by
      have := abs_nonneg x.1; have := abs_nonneg x.2.1; linarith [abs_nonneg x.2.2]
    simp [abs_eq_zero] at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro h; simp [h]

theorem gauge_neg (x : Pt) :
    gauge (-x.1, -x.2.1, -x.2.2) = gauge x := by
  simp [gauge]

theorem gauge_add_le (x y : Pt) :
    gauge (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) ≤ gauge x + gauge y := by
  unfold gauge
  have h1 := abs_add_le x.1 y.1
  have h2 := abs_add_le x.2.1 y.2.1
  have h3 := abs_add_le x.2.2 y.2.2
  linarith

theorem gauge_smul (lam : ℝ) (x : Pt) :
    gauge (lam * x.1, lam * x.2.1, lam * x.2.2) = |lam| * gauge x := by
  unfold gauge
  rw [abs_mul, abs_mul, abs_mul]; ring

/-- The unit ball of the gauge is midpoint-convex. -/
theorem gauge_midpoint {x y : Pt} (hx : gauge x ≤ 1) (hy : gauge y ≤ 1) :
    gauge ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2) ≤ 1 := by
  have h := gauge_add_le x y
  have h2 : gauge ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2)
      = (1 / 2) * gauge (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) := by
    have h3 := gauge_smul (1 / 2 : ℝ) (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
    simp only [gauge] at h3 ⊢
    rw [show (x.1 + y.1) / 2 = (1/2) * (x.1 + y.1) by ring,
      show (x.2.1 + y.2.1) / 2 = (1/2) * (x.2.1 + y.2.1) by ring,
      show (x.2.2 + y.2.2) / 2 = (1/2) * (x.2.2 + y.2.2) by ring]
    have h4 : |(1:ℝ)/2| = 1/2 := by norm_num
    rw [h4] at h3
    exact h3
  rw [h2]; linarith

/-- Every vertex lies on the unit sphere of the gauge. -/
theorem vertices_gauge :
    gauge vx = 1 ∧ gauge vx' = 1 ∧ gauge vy = 1 ∧
    gauge vy' = 1 ∧ gauge vz = 1 ∧ gauge vz' = 1 := by
  norm_num [gauge, vx, vx', vy, vy', vz, vz']

/-- Adjacent vertices are at squared distance `2` (edge `√2`); opposite
vertices at squared distance `4`: the octahedron is regular. -/
theorem edges_regular :
    distSq vx vy = 2 ∧ distSq vx vz = 2 ∧ distSq vy vz = 2 ∧
    distSq vx' vy' = 2 ∧ distSq vx vx' = 4 ∧ distSq vy vy' = 4 ∧
    distSq vz vz' = 4 := by
  norm_num [distSq, vx, vx', vy, vy', vz, vz']

/-- Volume of a regular octahedron of edge `a`. -/
noncomputable def octaVol (a : ℝ) : ℝ := Real.sqrt 2 / 3 * a ^ 3

theorem octaVol_pos {a : ℝ} (ha : 0 < a) : 0 < octaVol a := by
  unfold octaVol; positivity

/-- Edge `√2` (the unit `ℓ¹` ball) has volume `4/3`. -/
theorem octaVol_sqrt_two : octaVol (Real.sqrt 2) = 4 / 3 := by
  unfold octaVol
  have h : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem octaVol_smul (lam a : ℝ) :
    octaVol (lam * a) = lam ^ 3 * octaVol a := by
  unfold octaVol; ring

/-- Separation shadow: if two centres differ by a vector of gauge at
least `2`, the unit octahedra around them can meet only where the
gauge from each centre is at least `1` — interiors are disjoint in
this shadow.  Contrapositive form proved here. -/
theorem separation {p q m : Pt}
    (hp : gauge (m.1 - p.1, m.2.1 - p.2.1, m.2.2 - p.2.2) < 1)
    (hq : gauge (m.1 - q.1, m.2.1 - q.2.1, m.2.2 - q.2.2) < 1) :
    gauge (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) < 2 := by
  have h := gauge_add_le (p.1 - m.1, p.2.1 - m.2.1, p.2.2 - m.2.2)
    (m.1 - q.1, m.2.1 - q.2.1, m.2.2 - q.2.2)
  have hneg : gauge (p.1 - m.1, p.2.1 - m.2.1, p.2.2 - m.2.2)
      = gauge (m.1 - p.1, m.2.1 - p.2.1, m.2.2 - p.2.2) := by
    simp only [gauge]
    rw [show p.1 - m.1 = -(m.1 - p.1) by ring,
      show p.2.1 - m.2.1 = -(m.2.1 - p.2.1) by ring,
      show p.2.2 - m.2.2 = -(m.2.2 - p.2.2) by ring,
      abs_neg, abs_neg, abs_neg]
  have hsum : (p.1 - m.1 + (m.1 - q.1), p.2.1 - m.2.1 + (m.2.1 - q.2.1),
      p.2.2 - m.2.2 + (m.2.2 - q.2.2))
      = (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) := by
    apply Prod.ext <;> simp
  rw [hsum] at h
  rw [hneg] at h
  linarith

/-- Coordinate separation criterion: a single coordinate differing by
at least `2` already separates the centres in gauge. -/
theorem coord_separation {p q : Pt} (h : 2 ≤ |p.1 - q.1|) :
    2 ≤ gauge (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) := by
  unfold gauge
  have := abs_nonneg (p.2.1 - q.2.1)
  have := abs_nonneg (p.2.2 - q.2.2)
  linarith

/-- Density is at most `1` under volume additivity. -/
theorem density_le_one {vol cell : ℝ} (hcell : 0 < cell)
    (h : vol ≤ cell) : vol / cell ≤ 1 := by
  rw [div_le_one hcell]; exact h

/-- Density is scale invariant. -/
theorem density_scale {vol cell lam : ℝ} (hlam : lam ≠ 0) (hcell : cell ≠ 0) :
    (lam ^ 3 * vol) / (lam ^ 3 * cell) = vol / cell := by
  field_simp

/-- Lattice density of the unit octahedron (volume `4/3`) in a cell of
determinant `38/27` is exactly `18/19`. -/
theorem lattice_density : (4 / 3 : ℝ) / (38 / 27) = 18 / 19 := by norm_num

/-- Lattice density is antitone in the cell determinant. -/
theorem lattice_density_antitone {d₁ d₂ : ℝ} (h1 : 0 < d₁) (h : d₁ ≤ d₂) :
    (4 / 3) / d₂ ≤ (4 / 3) / d₁ := by
  apply div_le_div_of_nonneg_left (by norm_num) h1 h

/-- Cubic lattice with spacing `2`: density `1/6`, far below `18/19`. -/
theorem cubic_density : (4 / 3 : ℝ) / 8 = 1 / 6 ∧ (1 : ℝ) / 6 < 18 / 19 := by
  norm_num

/-- Catalogue arithmetic: `18/19` leaves a gap of `1/19` to full
density, and beats the sphere packing density shadow `0.74`. -/
theorem scale_window :
    (18 : ℝ) / 19 < 1 ∧ (1 : ℝ) - 18 / 19 = 1 / 19 ∧ (74 : ℝ) / 100 < 18 / 19 ∧
    (18 : ℝ) / 19 < 95 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Main subcase bundle. -/
theorem main_subcase :
    octaVol (Real.sqrt 2) = 4 / 3 ∧ (4 / 3 : ℝ) / (38 / 27) = 18 / 19 ∧
    gauge vx = 1 ∧ distSq vx vy = 2 := by
  exact ⟨octaVol_sqrt_two, lattice_density, vertices_gauge.1,
    edges_regular.1⟩

#print axioms gauge_nonneg
#print axioms gauge_eq_zero
#print axioms gauge_neg
#print axioms gauge_add_le
#print axioms gauge_smul
#print axioms gauge_midpoint
#print axioms vertices_gauge
#print axioms edges_regular
#print axioms octaVol_pos
#print axioms octaVol_sqrt_two
#print axioms octaVol_smul
#print axioms separation
#print axioms coord_separation
#print axioms density_le_one
#print axioms density_scale
#print axioms lattice_density
#print axioms lattice_density_antitone
#print axioms cubic_density
#print axioms scale_window
#print axioms main_subcase

end OctaPackingSubcases
