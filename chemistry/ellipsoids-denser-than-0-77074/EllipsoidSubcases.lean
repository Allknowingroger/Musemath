import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Non-progress subcases for `ellipsoids-denser-than-0-77074`
(Left to Solve chemistry iteration 14, entry 604).

Own explicit definitions: an ellipsoid of revolution with semi-axes
`a, a, a * t`, its volume, quadratic gauge form, and packing-density
shadows.  This does **not** claim the posed problem (pack identical
ellipsoids more densely than the record `0.770732`, reached by
ellipsoids of revolution of aspect ratio `sqrt 3` or `1 / sqrt 3`,
each touching 14 others; catalogue metadata), which is untouched.
-/

namespace EllipsoidSubcases

/-- Volume of an ellipsoid of revolution, semi-axes `a, a, a * t`. -/
noncomputable def ellVol (a t : ℝ) : ℝ := 4 * Real.pi / 3 * a ^ 3 * t

/-- Quadratic gauge form `x^2 + y^2 + (z / t)^2`; the ellipsoid is
its unit sublevel set (for `a = 1`). -/
noncomputable def qform (t x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + (z / t) ^ 2

/-- Packing density shadow: total ellipsoid volume over cell volume. -/
noncomputable def density (vol cell : ℝ) : ℝ := vol / cell

theorem sqrt_three_bounds : 1.73 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ellVol_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < ellVol a t := by
  unfold ellVol
  positivity

theorem ellVol_smul (s a t : ℝ) : ellVol (s * a) t = s ^ 3 * ellVol a t := by
  unfold ellVol; ring

theorem ellVol_sphere (a : ℝ) : ellVol a 1 = 4 * Real.pi / 3 * a ^ 3 := by
  unfold ellVol; ring

theorem ellVol_record_aspect :
    ellVol 1 (Real.sqrt 3) = 4 * Real.pi * Real.sqrt 3 / 3 := by
  unfold ellVol; ring

theorem ellVol_oblate_aspect :
    ellVol 1 (1 / Real.sqrt 3) = 4 * Real.pi / (3 * Real.sqrt 3) := by
  unfold ellVol; field_simp

/-- Reciprocal aspects have volumes whose product is the sphere's
squared shadow: `vol t * vol (1/t) = vol 1 ^ 2` at `a = 1`. -/
theorem ellVol_reciprocal {t : ℝ} (ht : t ≠ 0) :
    ellVol 1 t * ellVol 1 (1 / t) = (ellVol 1 1) ^ 2 := by
  unfold ellVol; field_simp

theorem qform_nonneg (t x y z : ℝ) : 0 ≤ qform t x y z := by
  unfold qform; positivity

theorem qform_zero_iff {t : ℝ} (ht : t ≠ 0) {x y z : ℝ} :
    qform t x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold qform
  constructor
  · intro h
    have h1 : x ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z / t)]
    have h2 : y ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z / t)]
    have h3 : (z / t) ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z / t)]
    refine ⟨pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h1,
      pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h2, ?_⟩
    have : z / t = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h3
    exact (div_eq_zero_iff).mp this |>.resolve_right ht
  · rintro ⟨rfl, rfl, rfl⟩; simp

theorem qform_smul (t s x y z : ℝ) :
    qform t (s * x) (s * y) (s * z) = s ^ 2 * qform t x y z := by
  unfold qform; ring

theorem qform_axis_points {t : ℝ} (ht : t ≠ 0) :
    qform t 1 0 0 = 1 ∧ qform t 0 1 0 = 1 ∧ qform t 0 0 t = 1 := by
  unfold qform
  refine ⟨by norm_num, by norm_num, ?_⟩
  field_simp
  norm_num

theorem qform_pole_at_record_aspect :
    qform (Real.sqrt 3) 0 0 1 = 1 / 3 := by
  unfold qform
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

/-- Parallelogram identity for the gauge form: midpoint convexity
shadow, the unit ellipsoid is convex along segments. -/
theorem qform_midpoint (t x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    qform t ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) ((z₁ + z₂) / 2)
      = (qform t x₁ y₁ z₁ + qform t x₂ y₂ z₂) / 2
        - qform t ((x₁ - x₂) / 2) ((y₁ - y₂) / 2) ((z₁ - z₂) / 2) := by
  unfold qform; ring

theorem qform_midpoint_le (t x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    qform t ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) ((z₁ + z₂) / 2)
      ≤ (qform t x₁ y₁ z₁ + qform t x₂ y₂ z₂) / 2 := by
  rw [qform_midpoint]
  have := qform_nonneg t ((x₁ - x₂) / 2) ((y₁ - y₂) / 2) ((z₁ - z₂) / 2)
  linarith

/-- Separation shadow: centres of two unit ellipsoids (same
orientation) whose gauge separation is below `2` have overlapping
interiors along the midpoint; contrapositively disjoint interiors
force `qform` of the centre difference at least `4` is *not* proved
here — only the midpoint computation is. -/
theorem separation_shadow (t x y z : ℝ) :
    qform t (x / 2) (y / 2) (z / 2) = qform t x y z / 4 := by
  unfold qform; ring

theorem density_le_one {vol cell : ℝ} (hcell : 0 < cell)
    (h : vol ≤ cell) : density vol cell ≤ 1 := by
  unfold density
  exact (div_le_one hcell).mpr h

theorem density_scale {s vol cell : ℝ} (hs : s ≠ 0) (hcell : cell ≠ 0) :
    density (s * vol) (s * cell) = density vol cell := by
  unfold density
  field_simp

/-- Affine invariance shadow: a diagonal affine map scales ellipsoid
volume and cell volume by the same factor, so density is unchanged.
This is why parallel ellipsoids cannot beat spheres by this route. -/
theorem density_affine {sx sy sz vol cell : ℝ}
    (h : sx * sy * sz ≠ 0) (hcell : cell ≠ 0) :
    density ((sx * sy * sz) * vol) ((sx * sy * sz) * cell)
      = density vol cell :=
  density_scale h hcell

theorem density_antitone_cell {vol c₁ c₂ : ℝ} (hvol : 0 ≤ vol)
    (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) :
    density vol c₂ ≤ density vol c₁ := by
  unfold density
  exact div_le_div_of_nonneg_left hvol hc₁ h

/-- The sphere density `pi / sqrt 18` is strictly below the ellipsoid
record threshold `0.77074`, by more than `0.03`. -/
theorem sphere_density_lt_record :
    Real.pi / Real.sqrt 18 < 0.77074 - 0.03 := by
  have hsqrt : (4.242 : ℝ) < Real.sqrt 18 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hpos]
  nlinarith [hpi, hsqrt, Real.pi_pos, mul_lt_mul_of_pos_left hsqrt (by norm_num : (0:ℝ) < 0.74074)]

/-- Conditional parallel-packing shadow: any packing whose density
is at most the sphere density does not reach the record. -/
theorem parallel_shadow {d : ℝ} (h : d ≤ Real.pi / Real.sqrt 18) :
    d < 0.77074 := by
  have := sphere_density_lt_record
  linarith

/-- Contact counting: average `14` contacts per ellipsoid in a
periodic packing of `n` ellipsoids gives `7 * n` contact pairs. -/
theorem contact_counting {n pairs : ℝ} (h : 2 * pairs = 14 * n) :
    pairs = 7 * n := by linarith

theorem scale_window :
    (0.770732 : ℝ) < 0.77074 ∧ (0.740480 : ℝ) < 0.770732
      ∧ 14 / 2 = 7 ∧ (1.73 : ℝ) ^ 2 < 3 ∧ (3 : ℝ) < 1.74 ^ 2 := by
  norm_num

theorem main_subcase :
    (∀ a t : ℝ, 0 < a → 0 < t → 0 < ellVol a t)
      ∧ Real.pi / Real.sqrt 18 < 0.77074 - 0.03
      ∧ qform (Real.sqrt 3) 0 0 1 = 1 / 3
      ∧ ellVol 1 (Real.sqrt 3) = 4 * Real.pi * Real.sqrt 3 / 3 := by
  exact ⟨fun a t ha ht => ellVol_pos ha ht, sphere_density_lt_record,
    qform_pole_at_record_aspect, ellVol_record_aspect⟩

#print axioms sqrt_three_bounds
#print axioms ellVol_pos
#print axioms ellVol_smul
#print axioms ellVol_sphere
#print axioms ellVol_record_aspect
#print axioms ellVol_oblate_aspect
#print axioms ellVol_reciprocal
#print axioms qform_nonneg
#print axioms qform_zero_iff
#print axioms qform_smul
#print axioms qform_axis_points
#print axioms qform_pole_at_record_aspect
#print axioms qform_midpoint
#print axioms qform_midpoint_le
#print axioms separation_shadow
#print axioms density_le_one
#print axioms density_scale
#print axioms density_affine
#print axioms density_antitone_cell
#print axioms sphere_density_lt_record
#print axioms parallel_shadow
#print axioms contact_counting
#print axioms scale_window
#print axioms main_subcase

end EllipsoidSubcases
