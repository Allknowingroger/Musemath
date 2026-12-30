import Mathlib.Tactic

/-!
# Ball packing average coordination above 12.6129: subcases

Own explicit definitions for the Left to Solve chemistry problem
`ball-packing-average-coordination-above-12-6129`.  Elementary
shadows only: average contact degree of a finite contact graph,
the equal-sphere cap at average 12 in degree form, two-class
families found by search whose average is exactly 12 or below
(FCC with octahedral-hole smalls, simple-cubic checkerboard
radii, and relatives), hole-radius ratios, and threshold
arithmetic for beating 12.6129.  They do not decide the posed
problem: no packing with average coordination above 12.6129 is
constructed or ruled out, and the exact posed definition of
average coordination (finite, periodic, or density limit) is
unpinned here.
-/

namespace BallPackingCoordinationSubcases

/-- The target threshold. -/
def target : ℝ := 12.6129

theorem target_gt_twelve : 12 < target := by
  unfold target; norm_num

theorem target_lt_thirteen : target < 13 := by
  unfold target; norm_num

/-- Average degree from a degree function on `Fin n`. -/
noncomputable def avgDegree {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  (∑ i, (c i : ℝ)) / n

/-- If every sphere has at most 12 contacts, the average is at
most 12 (the degree form of the equal-sphere cap). -/
theorem avg_le_twelve_of_forall_le {n : ℕ} (hn : 0 < n)
    (c : Fin n → ℕ) (h : ∀ i, c i ≤ 12) :
    avgDegree c ≤ 12 := by
  unfold avgDegree
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  calc (∑ i, (c i : ℝ)) ≤ ∑ _i : Fin n, (12 : ℝ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast h i
    _ = 12 * n := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- Beating the target forces some sphere to have at least 13
contacts. -/
theorem exists_ge_thirteen_of_avg_gt {n : ℕ} (hn : 0 < n)
    (c : Fin n → ℕ) (h : target < avgDegree c) :
    ∃ i, 13 ≤ c i := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h12 := avg_le_twelve_of_forall_le hn c (fun i => by have := hcon i; omega)
  linarith [target_gt_twelve]

/-- Beating the target also forces the contact count `E`, with
degree sum `2E`, above `6.30645 * n`. -/
theorem contacts_gt_of_avg_gt {n E : ℕ} (hn : 0 < n)
    (c : Fin n → ℕ) (hsum : (∑ i, (c i : ℝ)) = 2 * E)
    (h : target < avgDegree c) :
    6.30645 * (n : ℝ) < (E : ℝ) := by
  unfold avgDegree at h
  rw [hsum] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at h
  unfold target at h
  linarith

/-- Two-class average: equal numbers of degree-18 and degree-6
spheres average exactly 12 (FCC plus octahedral smalls, and the
simple-cubic checkerboard, both have degrees 18 and 6). -/
theorem two_class_18_6 (a : ℝ) (ha : 0 < a) :
    (18 * a + 6 * a) / (2 * a) = 12 := by
  field_simp; ring

/-- FCC plus tetrahedral-hole smalls: degrees 20, 4, 4. -/
theorem fcc_tetra_avg : (20 + 4 + 4 : ℝ) / 3 = 28 / 3 := by norm_num

theorem fcc_tetra_lt_twelve : (20 + 4 + 4 : ℝ) / 3 < 12 := by norm_num

/-- FCC plus octahedral and tetrahedral smalls: 26, 6, 4, 4. -/
theorem fcc_octa_tetra_avg : (26 + 6 + 4 + 4 : ℝ) / 4 = 10 := by norm_num

/-- Two-radius BCC shadow: degrees 14 and 8. -/
theorem bcc_avg : (14 + 8 : ℝ) / 2 = 11 := by norm_num

/-- Two-radius diamond shadow: degrees 16 and 4. -/
theorem diamond_avg : (16 + 4 : ℝ) / 2 = 10 := by norm_num

/-- Alternating-layer HCP shadow: degrees 12 and 6. -/
theorem hcp_layers_avg : (12 + 6 : ℝ) / 2 = 9 := by norm_num

/-- Apollonian limit shadow: each added sphere has 4 contacts,
so the average degree tends to 8. -/
theorem apollonian_shadow (a : ℝ) (ha : 0 < a) :
    (2 * (4 * a)) / a = 8 := by field_simp; norm_num

/-- Octahedral hole radius ratio `√2 - 1` for unit large spheres:
it is tangent to a large sphere at centre distance `√2`. -/
theorem octa_hole_tangent : (Real.sqrt 2 - 1) + 1 = Real.sqrt 2 := by ring

theorem octa_hole_bounds : 0.414 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 0.415 := by
  constructor <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- Tetrahedral hole radius ratio `√(3/2) - 1`. -/
theorem tetra_hole_tangent : (Real.sqrt (3 / 2) - 1) + 1 = Real.sqrt (3 / 2) := by ring

theorem tetra_hole_bounds :
    0.224 < Real.sqrt (3 / 2) - 1 ∧ Real.sqrt (3 / 2) - 1 < 0.225 := by
  constructor <;>
    nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ),
      Real.sq_sqrt (show (0:ℝ) ≤ 3 / 2 by norm_num)]

/-- Simple-cubic checkerboard radii `1/√2` and `1 - 1/√2` at unit
spacing: axial tangency, and large-large diagonal tangency. -/
theorem checkerboard_axial : 1 / Real.sqrt 2 + (1 - 1 / Real.sqrt 2) = 1 := by ring

theorem checkerboard_diagonal : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
  rw [mul_one_div, div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)]
  exact (Real.mul_self_sqrt (by norm_num)).symm

theorem checkerboard_small_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact h
  linarith

/-- Two-radius BCC radii `1/2` and `√3/2 - 1/2` at unit cell:
corner-body tangency at distance `√3/2`. -/
theorem bcc_tangent : (1 / 2 : ℝ) + (Real.sqrt 3 / 2 - 1 / 2) = Real.sqrt 3 / 2 := by ring

/-- If a fraction `f` of spheres have degree at most 6 and the
rest degree at most 18, beating the target forces
`f < 0.448925`. -/
theorem low_degree_fraction_bound {f avg : ℝ}
    (h : avg ≤ 18 - 12 * f) (hgt : target < avg) :
    f < 0.448925 := by
  unfold target at hgt; linarith

/-- Half the spheres at degree at most 6 and the rest at most 18
caps the average at 12. -/
theorem half_low_caps_twelve {avg : ℝ} (h : avg ≤ 18 - 12 * (1 / 2 : ℝ)) :
    avg ≤ 12 := by linarith

/-- Markov shadow: if the average exceeds the target and every
degree is at most `M`, the fraction with degree at least 13 is
positive; stated as the underlying arithmetic. -/
theorem excess_arithmetic {avg M f : ℝ} (_hM : 12 < M)
    (h : avg ≤ 12 * (1 - f) + M * f) (hgt : target < avg) :
    0.6129 < (M - 12) * f := by
  unfold target at hgt; nlinarith

/-- Search scale arithmetic. -/
theorem search_scale :
    (18 + 6 : ℝ) / 2 = 12 ∧ (20 + 4 + 4 : ℝ) / 3 < 12 ∧
    (14 + 8 : ℝ) / 2 = 11 ∧ (12 : ℝ) < 12.6129 ∧
    (126129 : ℝ) / 10000 / 2 = 126129 / 20000 ∧ (18 - 126129 / 10000) / 12 = 53871 / 120000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Main subcase conjunction. -/
theorem main_subcase :
    12 < target ∧ target < 13 ∧
    (∀ a : ℝ, 0 < a → (18 * a + 6 * a) / (2 * a) = 12) ∧
    (20 + 4 + 4 : ℝ) / 3 = 28 / 3 ∧
    (26 + 6 + 4 + 4 : ℝ) / 4 = 10 ∧
    (14 + 8 : ℝ) / 2 = 11 ∧
    (16 + 4 : ℝ) / 2 = 10 ∧
    (12 + 6 : ℝ) / 2 = 9 := by
  refine ⟨target_gt_twelve, target_lt_thirteen, two_class_18_6,
    fcc_tetra_avg, fcc_octa_tetra_avg, bcc_avg, diamond_avg,
    hcp_layers_avg⟩

#print axioms target_gt_twelve
#print axioms target_lt_thirteen
#print axioms avg_le_twelve_of_forall_le
#print axioms exists_ge_thirteen_of_avg_gt
#print axioms contacts_gt_of_avg_gt
#print axioms two_class_18_6
#print axioms fcc_tetra_avg
#print axioms fcc_tetra_lt_twelve
#print axioms fcc_octa_tetra_avg
#print axioms bcc_avg
#print axioms diamond_avg
#print axioms hcp_layers_avg
#print axioms apollonian_shadow
#print axioms octa_hole_tangent
#print axioms octa_hole_bounds
#print axioms tetra_hole_tangent
#print axioms tetra_hole_bounds
#print axioms checkerboard_axial
#print axioms checkerboard_diagonal
#print axioms checkerboard_small_pos
#print axioms bcc_tangent
#print axioms low_degree_fraction_bound
#print axioms half_low_caps_twelve
#print axioms excess_arithmetic
#print axioms search_scale
#print axioms main_subcase

end BallPackingCoordinationSubcases
