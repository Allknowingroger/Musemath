import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rock-salt two-sphere packing subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`rock-salt-densest-packing-of-two-sphere-sizes`.  These are
elementary subcases only: the small radius `√2 - 1`, sphere volumes,
the exact rock-salt (NaCl) density `(5/3 - √2)π`, its contact
distances, comparisons with the caesium-chloride and equal-sphere
densities, and the fact that the rock-salt density, as a function of
the radius ratio in `[0, 1]`, is maximised exactly at `√2 - 1`.
They do not prove that rock salt is the densest packing of spheres
of radii `1` and `√2 - 1`.
-/

namespace RockSaltSubcases

/-- The small radius. -/
noncomputable def rad : ℝ := Real.sqrt 2 - 1

/-- Volume of a sphere of radius `R`. -/
noncomputable def sphereVol (R : ℝ) : ℝ := 4 * Real.pi / 3 * R ^ 3

/-- Density of `nL` unit spheres and `nS` small spheres in a cubic
cell of side `a`. -/
noncomputable def cellDensity (nL nS : ℝ) (a : ℝ) : ℝ :=
  (nL * sphereVol 1 + nS * sphereVol rad) / a ^ 3

/-- Rock-salt density as a function of the radius ratio `s ∈ [0,1]`:
for `s ≤ √2 - 1` the large spheres touch each other first
(cell side `2√2`); above it large--small contacts set the cell
side `2(1+s)`. -/
noncomputable def naclDensityOf (s : ℝ) : ℝ :=
  if s ≤ rad then Real.pi * (1 + s ^ 3) / (3 * Real.sqrt 2)
  else 2 * Real.pi / 3 * ((1 + s ^ 3) / (1 + s) ^ 3)

theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem rad_pos : 0 < rad := by
  unfold rad
  have h := sqrt_two_bounds.1; linarith

theorem rad_lt_half : rad < 1 / 2 := by
  unfold rad
  have h := sqrt_two_bounds.2; linarith

theorem one_add_rad : 1 + rad = Real.sqrt 2 := by unfold rad; ring

theorem rad_sq_add : rad ^ 2 + 2 * rad = 1 := by
  unfold rad
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

theorem rad_cube : rad ^ 3 = 5 * Real.sqrt 2 - 7 := by
  unfold rad
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h, sq_nonneg (Real.sqrt 2 - 1)]

theorem sphereVol_pos {R : ℝ} (hR : 0 < R) : 0 < sphereVol R := by
  unfold sphereVol
  positivity

theorem sphereVol_smul (c R : ℝ) : sphereVol (c * R) = c ^ 3 * sphereVol R := by
  unfold sphereVol; ring

theorem nacl_density :
    cellDensity 4 4 (2 * Real.sqrt 2) = (5 / 3 - Real.sqrt 2) * Real.pi := by
  unfold cellDensity sphereVol
  rw [rad_cube]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, h2]
  have h3 : (2 * Real.sqrt 2) ^ 3 = 16 * Real.sqrt 2 := by
    rw [mul_pow, h3']; ring
  rw [h3]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [h2]

theorem nacl_density_bounds :
    (0.79 : ℝ) < (5 / 3 - Real.sqrt 2) * Real.pi ∧
      (5 / 3 - Real.sqrt 2) * Real.pi < 0.812542027810834 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  constructor
  · nlinarith [Real.pi_gt_d2, h2, Real.pi_pos]
  · nlinarith [Real.pi_lt_d2, h1, Real.pi_pos]

/-- Contact distances in the rock-salt cell of side `2√2`:
large--small neighbours are at half the cell side, large--large
neighbours at `cell / √2`, and small--small neighbours are strictly
further apart than twice the small radius. -/
theorem nacl_contacts :
    (2 * Real.sqrt 2) / 2 = 1 + rad ∧
      (2 * Real.sqrt 2) / Real.sqrt 2 = 2 ∧
      2 * rad < 2 := by
  refine ⟨by rw [one_add_rad]; ring, ?_, by have := rad_lt_half; linarith⟩
  field_simp

theorem cscl_density :
    cellDensity 1 1 2 = Real.pi * (5 * Real.sqrt 2 - 6) / 6 := by
  unfold cellDensity sphereVol
  rw [rad_cube]; ring

theorem cscl_lt_nacl :
    cellDensity 1 1 2 < cellDensity 4 4 (2 * Real.sqrt 2) := by
  rw [cscl_density, nacl_density]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have key : 11 * Real.sqrt 2 < 16 := by nlinarith [h2, hs]
  nlinarith [Real.pi_pos, key]

theorem equal_sphere_lt_nacl :
    Real.pi / Real.sqrt 18 < (5 / 3 - Real.sqrt 2) * Real.pi := by
  have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18:ℝ) = 9 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h18]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have key : (7:ℝ) < 5 * Real.sqrt 2 := by nlinarith [h2, hs]
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 * Real.sqrt 2)]
  nlinarith [Real.pi_pos, key, h2]

theorem density_le_one {vol cell : ℝ} (hcell : 0 < cell) (h : vol ≤ cell) :
    vol / cell ≤ 1 := by
  rw [div_le_one hcell]; exact h

theorem density_scale {vol cell c : ℝ} (hc : c ≠ 0) :
    (c ^ 3 * vol) / (c ^ 3 * cell) = vol / cell := by
  field_simp

theorem cellDensity_antitone {nL nS a b : ℝ}
    (hn : 0 ≤ nL * sphereVol 1 + nS * sphereVol rad)
    (ha : 0 < a) (hab : a ≤ b) :
    cellDensity nL nS b ≤ cellDensity nL nS a := by
  unfold cellDensity
  apply div_le_div_of_nonneg_left hn (by positivity)
  exact pow_le_pow_left₀ ha.le hab 3

/-- Separation shadow: a point within `R` of one centre and within
`S` of another forces the centres to be closer than `R + S`. -/
theorem separation_shadow {dpx dqx dpq R S : ℝ}
    (htri : dpq ≤ dpx + dqx) (h1 : dpx < R) (h2 : dqx < S) :
    dpq < R + S := by linarith

/-- Contact counting: if each of `nL` large spheres has 6 small
neighbours and there are equally many small spheres, the average
number of large neighbours of a small sphere is 6. -/
theorem contact_counting {nL nS contacts : ℝ}
    (hL : contacts = 6 * nL) (heq : nS = nL) (hn : nL ≠ 0) :
    contacts / nS = 6 := by
  rw [hL, heq]; field_simp

/-- The ratio `(1+s³)/(1+s)³` is antitone on `[0,1]`, via the exact
factorisation
`(1+r³)(1+s)³ - (1+s³)(1+r)³ = 3(r+1)(r-s)(s+1)(rs-1)`. -/
theorem ratio_antitone {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    (1 + s ^ 3) / (1 + s) ^ 3 ≤ (1 + r ^ 3) / (1 + r) ^ 3 := by
  have hr1 : (0:ℝ) < 1 + r := by linarith
  have hs1 : (0:ℝ) < 1 + s := by linarith
  rw [div_le_iff₀ (pow_pos hs1 3), div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hr1 3)]
  have hfact : (1 + r ^ 3) * (1 + s) ^ 3 - (1 + s ^ 3) * (1 + r) ^ 3
      = 3 * (r + 1) * (r - s) * (s + 1) * (r * s - 1) := by ring
  have hrs1 : r * s ≤ 1 := by nlinarith [hr, hrs, hs]
  nlinarith [hfact, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r + 1)
    (by linarith : (0:ℝ) ≤ s - r)) (by linarith : (0:ℝ) ≤ s + 1),
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r + 1)
    (by linarith : (0:ℝ) ≤ s - r)) (by linarith : (0:ℝ) ≤ s + 1))
    (by linarith : (0:ℝ) ≤ 1 - r * s)]

/-- The rock-salt density over radius ratios in `[0,1]` is maximised
at `s = √2 - 1`, with value `(5/3 - √2)π`. -/
theorem nacl_densityOf_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    naclDensityOf s ≤ (5 / 3 - Real.sqrt 2) * Real.pi := by
  unfold naclDensityOf
  by_cases h : s ≤ rad
  · rw [if_pos h]
    have hcube : s ^ 3 ≤ rad ^ 3 :=
      pow_le_pow_left₀ hs0 h 3
    rw [rad_cube] at hcube
    have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 3 * Real.sqrt 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.pi_pos, hcube, h2, hs2]
  · rw [if_neg h]
    push Not at h
    have hratio := ratio_antitone rad_pos.le h.le hs1
    rw [rad_cube, one_add_rad] at hratio
    have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : (1 + (5 * Real.sqrt 2 - 7)) / (Real.sqrt 2) ^ 3
        = (5 / 3 - Real.sqrt 2) * 3 / 2 := by
      field_simp
      nlinarith [h2]
    rw [hval] at hratio
    nlinarith [Real.pi_pos, hratio]

theorem nacl_densityOf_rad :
    naclDensityOf rad = (5 / 3 - Real.sqrt 2) * Real.pi := by
  unfold naclDensityOf
  rw [if_pos le_rfl, rad_cube]
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h2]

theorem scale_window :
    (0.79 : ℝ) < 0.7931048178246223 ∧
      (0.7931048178246223 : ℝ) < 0.812542027810834 ∧
      (0.7404804896930611 : ℝ) < 0.7931048178246223 := by
  norm_num

theorem main_subcase :
    cellDensity 4 4 (2 * Real.sqrt 2) = (5 / 3 - Real.sqrt 2) * Real.pi ∧
      cellDensity 1 1 2 < cellDensity 4 4 (2 * Real.sqrt 2) ∧
      Real.pi / Real.sqrt 18 < (5 / 3 - Real.sqrt 2) * Real.pi ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        naclDensityOf s ≤ (5 / 3 - Real.sqrt 2) * Real.pi := by
  exact ⟨nacl_density, cscl_lt_nacl, equal_sphere_lt_nacl,
    fun s h0 h1 => nacl_densityOf_le h0 h1⟩

#print axioms sqrt_two_bounds
#print axioms rad_pos
#print axioms rad_lt_half
#print axioms one_add_rad
#print axioms rad_sq_add
#print axioms rad_cube
#print axioms sphereVol_pos
#print axioms sphereVol_smul
#print axioms nacl_density
#print axioms nacl_density_bounds
#print axioms nacl_contacts
#print axioms cscl_density
#print axioms cscl_lt_nacl
#print axioms equal_sphere_lt_nacl
#print axioms density_le_one
#print axioms density_scale
#print axioms cellDensity_antitone
#print axioms separation_shadow
#print axioms contact_counting
#print axioms ratio_antitone
#print axioms nacl_densityOf_le
#print axioms nacl_densityOf_rad
#print axioms scale_window
#print axioms main_subcase

end RockSaltSubcases
