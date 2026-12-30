import Mathlib.Tactic

/-!
Non-progress subcases for
`lennard-jones-plane-ground-state-triangular`
(Left to Solve chemistry iteration 27, entry 617; general
catalogue).

Posed target (catalogue title): does the Lennard--Jones
potential give the triangular crystal as the ground state in
two dimensions?  No exact statement was extracted (desk outage;
chosen from stored catalogue ID/title metadata, `known` fields
not printed).  Own explicit definitions below: the pair
potential `lj r = r⁻¹² - 2 r⁻⁶` (minimum `-1` at `r = 1`), the
`4ε` form, abstract lattice-sum scale optimisation, shell and
coordination energy shadows, and the six triangular-lattice
nearest neighbours.  This does **not** claim the posed problem,
which is untouched: no comparison over all planar
configurations is proved.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace LjPlaneSubcases

/-- Lennard--Jones pair potential, minimum `-1` at `r = 1`. -/
noncomputable def lj (r : ℝ) : ℝ := (r ^ 12)⁻¹ - 2 * (r ^ 6)⁻¹

/-- The `4ε` form with `ε = σ = 1`. -/
noncomputable def lj4 (r : ℝ) : ℝ := 4 * ((r ^ 12)⁻¹ - (r ^ 6)⁻¹)

theorem lj_one : lj 1 = -1 := by norm_num [lj]

theorem lj4_one : lj4 1 = 0 := by norm_num [lj4]

/-- With `t = r⁻⁶`, `lj r + 1 = (t - 1)²`. -/
theorem lj_add_one {r : ℝ} (hr : r ≠ 0) :
    lj r + 1 = ((r ^ 6)⁻¹ - 1) ^ 2 := by
  unfold lj
  field_simp
  ring

theorem lj_ge_neg_one {r : ℝ} (hr : r ≠ 0) : -1 ≤ lj r := by
  have h := lj_add_one hr
  have h2 : 0 ≤ ((r ^ 6)⁻¹ - 1) ^ 2 := sq_nonneg _
  linarith

theorem lj_eq_neg_one_iff {r : ℝ} (hr : 0 < r) :
    lj r = -1 ↔ r = 1 := by
  constructor
  · intro h
    have h2 := lj_add_one (ne_of_gt hr)
    rw [h] at h2
    have h3 : (r ^ 6)⁻¹ - 1 = 0 := by
      have : ((r ^ 6)⁻¹ - 1) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp this
    have h4 : (r ^ 6)⁻¹ = 1 := by linarith
    have h5 : r ^ 6 = 1 := by
      have := congrArg Inv.inv h4
      simpa using this
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · have := pow_lt_one₀ hr.le hlt (by norm_num : (6:ℕ) ≠ 0)
      linarith
    · exact heq
    · have := one_lt_pow₀ hgt (by norm_num : (6:ℕ) ≠ 0)
      linarith
  · intro h; rw [h]; exact lj_one

/-- Sign: `lj r < 0` iff `r⁶ > 1/2` (for `r > 0`). -/
theorem lj_neg_iff {r : ℝ} (hr : 0 < r) :
    lj r < 0 ↔ 1 / 2 < r ^ 6 := by
  have h6 : (0:ℝ) < r ^ 6 := pow_pos hr 6
  set t : ℝ := (r ^ 6)⁻¹ with ht
  have htpos : 0 < t := inv_pos.mpr h6
  have htmul : t * r ^ 6 = 1 := inv_mul_cancel₀ (ne_of_gt h6)
  have hlj : lj r = t ^ 2 - 2 * t := by
    unfold lj
    rw [← ht]
    have h2 : (r ^ 12)⁻¹ = t ^ 2 := by
      rw [ht, ← inv_pow]; ring_nf
    rw [h2]
  rw [hlj]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 : (2:ℝ) ≤ t := by nlinarith
    nlinarith [sq_nonneg (t - 1)]
  · intro h
    have h1 : t < 2 := by nlinarith
    nlinarith

theorem lj_pos_of_small {r : ℝ} (hr : 0 < r) (h : r ^ 6 < 1 / 2) :
    0 < lj r := by
  have h6 : (0:ℝ) < r ^ 6 := pow_pos hr 6
  set t : ℝ := (r ^ 6)⁻¹ with ht
  have htpos : 0 < t := inv_pos.mpr h6
  have htmul : t * r ^ 6 = 1 := inv_mul_cancel₀ (ne_of_gt h6)
  have hlj : lj r = t ^ 2 - 2 * t := by
    unfold lj
    rw [← ht]
    have h2 : (r ^ 12)⁻¹ = t ^ 2 := by
      rw [ht, ← inv_pow]; ring_nf
    rw [h2]
  rw [hlj]
  have h1 : (2:ℝ) < t := by nlinarith
  nlinarith [sq_nonneg (t - 1)]

/-- The `4ε` form is at least `-1`, with equality iff `r⁶ = 2`. -/
theorem lj4_add_one {r : ℝ} (hr : r ≠ 0) :
    lj4 r + 1 = (2 * (r ^ 6)⁻¹ - 1) ^ 2 := by
  unfold lj4
  field_simp
  ring

theorem lj4_ge_neg_one {r : ℝ} (hr : r ≠ 0) : -1 ≤ lj4 r := by
  have h := lj4_add_one hr
  have h2 : 0 ≤ (2 * (r ^ 6)⁻¹ - 1) ^ 2 := sq_nonneg _
  linarith

theorem lj4_eq_neg_one_iff {r : ℝ} (hr : 0 < r) :
    lj4 r = -1 ↔ r ^ 6 = 2 := by
  constructor
  · intro h
    have h2 := lj4_add_one (ne_of_gt hr)
    rw [h] at h2
    have h3 : 2 * (r ^ 6)⁻¹ - 1 = 0 := by
      have : (2 * (r ^ 6)⁻¹ - 1) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp this
    have h6 : (r ^ 6) ≠ 0 := ne_of_gt (pow_pos hr 6)
    field_simp at h3 ⊢
    linarith
  · intro h
    have h2 := lj4_add_one (ne_of_gt hr)
    rw [h] at h2
    norm_num at h2 ⊢
    linarith

/-- Abstract lattice-sum energy at scale `a`, with
`x = a⁻⁶`: `E = (S₁₂ x² - 2 S₆ x) / 2`. -/
noncomputable def scaleEnergy (S6 S12 x : ℝ) : ℝ :=
  (S12 * x ^ 2 - 2 * S6 * x) / 2

/-- Completing the square:
`S₁₂ · (2E) + S₆² = (S₁₂ x - S₆)²`. -/
theorem scaleEnergy_square (S6 S12 x : ℝ) :
    S12 * (2 * scaleEnergy S6 S12 x) + S6 ^ 2
      = (S12 * x - S6) ^ 2 := by
  unfold scaleEnergy; ring

/-- Scale-optimised lattice energy is at least
`-S₆² / (2 S₁₂)` when `S₁₂ > 0`. -/
theorem scaleEnergy_ge {S6 S12 x : ℝ} (h : 0 < S12) :
    -S6 ^ 2 / (2 * S12) ≤ scaleEnergy S6 S12 x := by
  have hsq := scaleEnergy_square S6 S12 x
  have h2 : 0 ≤ (S12 * x - S6) ^ 2 := sq_nonneg _
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * S12)]
  nlinarith

theorem scaleEnergy_eq_iff {S6 S12 x : ℝ} (h : 0 < S12) :
    scaleEnergy S6 S12 x = -S6 ^ 2 / (2 * S12)
      ↔ x = S6 / S12 := by
  have hsq := scaleEnergy_square S6 S12 x
  constructor
  · intro he
    have h2 : (S12 * x - S6) ^ 2 = 0 := by
      rw [he] at hsq
      field_simp at hsq
      nlinarith
    have h3 : S12 * x - S6 = 0 :=
      pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h2
    field_simp
    linarith
  · intro hx
    rw [hx]
    unfold scaleEnergy
    field_simp
    ring

/-- A shell of `m` neighbours all at the pair minimum
contributes `-m/2` per particle.  Triangular `m = 6` gives
`-3`, square/kagome `m = 4` gives `-2`, honeycomb `m = 3`
gives `-3/2`. -/
theorem shell_energy (m : ℕ) :
    (m : ℝ) / 2 * lj 1 = -(m : ℝ) / 2 := by
  rw [lj_one]; ring

theorem shell_triangular : (6:ℝ) / 2 * lj 1 = -3 := by
  rw [lj_one]; norm_num

theorem shell_square : (4:ℝ) / 2 * lj 1 = -2 := by
  rw [lj_one]; norm_num

theorem shell_honeycomb : (3:ℝ) / 2 * lj 1 = -3 / 2 := by
  rw [lj_one]; norm_num

/-- Coordination shadow: half the sum over any finite set of
pair terms is at least minus half the number of terms. -/
theorem half_sum_ge {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, r i ≠ 0) :
    -(s.card : ℝ) / 2 ≤ (∑ i ∈ s, lj (r i)) / 2 := by
  have h : ∀ i ∈ s, (-1 : ℝ) ≤ lj (r i) :=
    fun i hi => lj_ge_neg_one (hr i hi)
  have hsum := Finset.sum_le_sum h
  simp at hsum
  linarith

/-- Squared length in the plane. -/
def normSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- The three positive triangular-lattice neighbour vectors
`(1,0)`, `(1/2, √3/2)`, `(-1/2, √3/2)` have squared length
`1`; with their negatives these are the six nearest
neighbours. -/
theorem tri_neighbours_normSq :
    normSq (1, 0) = 1 ∧
    normSq (1 / 2, Real.sqrt 3 / 2) = 1 ∧
    normSq (-1 / 2, Real.sqrt 3 / 2) = 1 := by
  refine ⟨by norm_num [normSq], ?_, ?_⟩ <;>
    simp only [normSq, div_pow, sqrt3_sq] <;> norm_num

theorem normSq_neg (p : ℝ × ℝ) : normSq (-p.1, -p.2) = normSq p := by
  simp [normSq]

/-- Triangular primitive cell area `√3/2 < 1` (square cell
area), so at equal nearest-neighbour distance the triangular
lattice is denser; density `2/√3 > 1`. -/
theorem tri_cell_area_lt_one : Real.sqrt 3 / 2 < 1 := by
  have h : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem tri_density_gt_one : 1 < 2 / Real.sqrt 3 := by
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ h3]; linarith

/-- Search-value ordering (scale-optimised lattice energies
from `ljplane27_search.py`, recorded as exact decimals):
triangular below oblique 70° below square below kagome below
honeycomb. -/
theorem search_ordering :
    (-338212331 : ℝ) / 100000000 < -306603879 / 100000000 ∧
    (-306603879 : ℝ) / 100000000 < -267044265 / 100000000 ∧
    (-267044265 : ℝ) / 100000000 < -228983742 / 100000000 ∧
    (-228983742 : ℝ) / 100000000 < -181615387 / 100000000 := by
  norm_num

theorem scale_window :
    (990 : ℝ) / 1000 < 990194 / 1000000 ∧
    (990194 : ℝ) / 1000000 < 991 / 1000 ∧
    (6:ℕ) > 4 ∧ (4:ℕ) > 3 := by
  norm_num

theorem main_subcase :
    lj 1 = -1 ∧
    (∀ r : ℝ, r ≠ 0 → -1 ≤ lj r) ∧
    (6:ℝ) / 2 * lj 1 = -3 ∧
    (4:ℝ) / 2 * lj 1 = -2 ∧
    normSq (1 / 2, Real.sqrt 3 / 2) = 1 ∧
    Real.sqrt 3 / 2 < 1 := by
  exact ⟨lj_one, fun r hr => lj_ge_neg_one hr, shell_triangular,
    shell_square, tri_neighbours_normSq.2.1, tri_cell_area_lt_one⟩

#print axioms lj_one
#print axioms lj4_one
#print axioms lj_add_one
#print axioms lj_ge_neg_one
#print axioms lj_eq_neg_one_iff
#print axioms lj_neg_iff
#print axioms lj_pos_of_small
#print axioms lj4_add_one
#print axioms lj4_ge_neg_one
#print axioms lj4_eq_neg_one_iff
#print axioms scaleEnergy_square
#print axioms scaleEnergy_ge
#print axioms scaleEnergy_eq_iff
#print axioms shell_energy
#print axioms shell_triangular
#print axioms shell_square
#print axioms shell_honeycomb
#print axioms half_sum_ge
#print axioms tri_neighbours_normSq
#print axioms normSq_neg
#print axioms tri_cell_area_lt_one
#print axioms tri_density_gt_one
#print axioms search_ordering
#print axioms scale_window
#print axioms main_subcase

end LjPlaneSubcases
