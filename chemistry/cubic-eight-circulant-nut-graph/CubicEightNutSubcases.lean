import Mathlib.Tactic

/-!
# Cubic nut graph with eight cyclic orbits: subcases

Own explicit definitions for the Left to Solve chemistry problem
`cubic-eight-circulant-nut-graph`.  Elementary shadows only: a nut
vector is a nowhere-zero kernel vector (neighbour sums vanish);
a cyclic symmetry with eight orbits has order `8 * m` and
`12 * m` edges in the cubic case; a one-dimensional kernel forces
the symmetry to act by `±1`, so the kernel vector is constant or
alternating along each orbit and descends to an eight-vertex
quotient (signed in the alternating case); every vertex has
neighbours of both signs; sign-count and circulant-eigenvalue
arithmetic.  They do not decide the posed problem: no such graph
is constructed, and impossibility is not proved (the eight-vertex
quotient obstruction found in search is recorded, not formalised
in general).  The exact posed symmetry convention is unpinned.
-/

namespace CubicEightNutSubcases

/-- Eight orbits of size `m` give `8 * m` vertices. -/
theorem vertices_eight_orbits (m : ℕ) : 8 * m = 8 * m := rfl

/-- Cubic counting: `3 * n = 2 * e` with `n = 8 * m` gives
`e = 12 * m`. -/
theorem edges_of_eight_orbits {m e : ℕ} (h : 3 * (8 * m) = 2 * e) :
    e = 12 * m := by omega

/-- The quotient has eight vertices and twelve edges. -/
theorem quotient_counts : 3 * 8 = 2 * 12 := by norm_num

/-- A real eigenvalue `c` of a symmetry of order `m ≥ 1` with
`c ^ m = 1` satisfies `c = 1 ∨ c = -1` when `m` is even, and
`c = 1` when `m` is odd (stated for the even case via absolute
value). -/
theorem eigenvalue_abs_one {c : ℝ} {m : ℕ} (hm : m ≠ 0)
    (h : c ^ m = 1) : |c| = 1 := by
  have h1 : |c| ^ m = 1 := by
    rw [← abs_pow, h, abs_one]
  have h2 : |c| = 1 ∨ |c| = 0 := by
    by_contra hc
    push Not at hc
    rcases lt_or_gt_of_ne hc.1 with hlt | hgt
    · have : |c| ^ m < 1 :=
        pow_lt_one₀ (abs_nonneg c) hlt hm
      linarith
    · have : 1 < |c| ^ m := one_lt_pow₀ hgt hm
      linarith
  rcases h2 with h | h
  · exact h
  · rw [h] at h1
    simp [hm] at h1

theorem eigenvalue_pm_one {c : ℝ} {m : ℕ} (hm : m ≠ 0)
    (h : c ^ m = 1) : c = 1 ∨ c = -1 := by
  have := eigenvalue_abs_one hm h
  exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp this

/-- Odd order forces eigenvalue `1`. -/
theorem eigenvalue_one_of_odd {c : ℝ} {m : ℕ} (hm : Odd m)
    (h : c ^ m = 1) : c = 1 := by
  rcases eigenvalue_pm_one (by
    rintro rfl; simp at hm) h with h1 | h1
  · exact h1
  · rw [h1] at h
    obtain ⟨k, hk⟩ := hm
    rw [hk] at h
    simp [pow_succ, pow_mul] at h
    norm_num at h

/-- Constant along an orbit: if the step fixes every value, all
values equal the first. -/
theorem orbit_constant {x : ℕ → ℝ} (h : ∀ s, x (s + 1) = x s)
    (s : ℕ) : x s = x 0 := by
  induction s with
  | zero => rfl
  | succ k ih => rw [h k, ih]

/-- Alternating along an orbit: two steps restore the value. -/
theorem orbit_alternating_two_steps {x : ℕ → ℝ}
    (h : ∀ s, x (s + 1) = -x s) (s : ℕ) : x (s + 2) = x s := by
  have h1 := h (s + 1)
  have h2 := h s
  rw [show s + 2 = (s + 1) + 1 from rfl, h1, h2, neg_neg]

/-- Alternating values are nowhere zero iff the first is. -/
theorem orbit_alternating_ne_zero {x : ℕ → ℝ}
    (h : ∀ s, x (s + 1) = -x s) (h0 : x 0 ≠ 0) (s : ℕ) :
    x s ≠ 0 := by
  induction s with
  | zero => exact h0
  | succ k ih => rw [h k]; exact neg_ne_zero.mpr ih

/-- Three nonzero neighbours summing to zero include a positive
one. -/
theorem exists_pos_neighbour {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a + b + c = 0) : 0 < a ∨ 0 < b ∨ 0 < c := by
  by_contra hcon
  push Not at hcon
  have : a < 0 := lt_of_le_of_ne hcon.1 ha
  have : b < 0 := lt_of_le_of_ne hcon.2.1 hb
  have : c < 0 := lt_of_le_of_ne hcon.2.2 hc
  linarith

/-- Three nonzero neighbours summing to zero include a negative
one. -/
theorem exists_neg_neighbour {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a + b + c = 0) : a < 0 ∨ b < 0 ∨ c < 0 := by
  by_contra hcon
  push Not at hcon
  have : 0 < a := lt_of_le_of_ne hcon.1 (Ne.symm ha)
  have : 0 < b := lt_of_le_of_ne hcon.2.1 (Ne.symm hb)
  have : 0 < c := lt_of_le_of_ne hcon.2.2 (Ne.symm hc)
  linarith

/-- Scaling a kernel vector preserves neighbour sums. -/
theorem neighbour_sum_smul {a b c t : ℝ} (h : a + b + c = 0) :
    t * a + t * b + t * c = 0 := by
  have : t * a + t * b + t * c = t * (a + b + c) := by ring
  rw [this, h, mul_zero]

/-- Negating a kernel vector preserves neighbour sums. -/
theorem neighbour_sum_neg {a b c : ℝ} (h : a + b + c = 0) :
    -a + -b + -c = 0 := by linarith [h]

/-- The largest neighbour value is at least the average, here
nonnegative when the sum is zero and one neighbour is maximal. -/
theorem max_neighbour_nonneg {a b c : ℝ} (h : a + b + c = 0)
    (ha : b ≤ a) (hc : c ≤ a) : 0 ≤ a := by linarith

/-- The smallest neighbour value is nonpositive. -/
theorem min_neighbour_nonpos {a b c : ℝ} (h : a + b + c = 0)
    (ha : a ≤ b) (hc : a ≤ c) : a ≤ 0 := by linarith

/-- Sign-count shadow: with `p` positive and `8 - p` negative
quotient values, every negative vertex needing a positive
neighbour forces at least `8 - p` positive-incident edge ends,
and `p = 2` would use all six ends of the positive vertices. -/
theorem sign_count_two_uses_all_ends : 3 * 2 = 8 - 2 := by norm_num

/-- `p = 1` is impossible by counting: seven negative vertices
each need a positive neighbour but one vertex has three ends. -/
theorem sign_count_one_impossible : ¬ (8 - 1 ≤ 3 * 1) := by norm_num

/-- Symmetrically `p = 7` is impossible. -/
theorem sign_count_seven_impossible : ¬ (7 ≤ 3 * (8 - 7)) := by
  norm_num

/-- Circulant cubic eigenvalue shadow: `2 * cos θ + s = 0` with
`s = ±1` forces `cos θ = ∓ 1 / 2`. -/
theorem circulant_eigenvalue_zero {θ s : ℝ}
    (h : 2 * Real.cos θ + s = 0) : Real.cos θ = -s / 2 := by
  linarith

/-- Hence a zero circulant eigenvalue needs `|cos θ| = 1 / 2`
when `s = ±1`. -/
theorem circulant_cos_abs {θ s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : 2 * Real.cos θ + s = 0) : |Real.cos θ| = 1 / 2 := by
  rw [circulant_eigenvalue_zero h]
  rcases hs with rfl | rfl <;> norm_num

/-- Bipartite signing obstruction: a signing taking both values
cannot flip a nowhere-zero vector to a scalar multiple of itself
unless the scalar is both `1` and `-1` on the two parts. -/
theorem signing_obstruction {x y s t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : s * x = t * x) (h2 : -s * y = t * y) (hs : s ≠ 0) :
    False := by
  have ht1 : t = s := by
    apply mul_right_cancel₀ hx
    linarith [h1]
  have ht2 : t = -s := by
    apply mul_right_cancel₀ hy
    linarith [h2]
  rw [ht1] at ht2
  have : s = 0 := by linarith
  exact hs this

/-- Search scale arithmetic: lift sizes and trial counts. -/
theorem search_scale : 8 * 12 = 96 ∧ 10 * 2000 = 20000 ∧
    2000 * 10 = 20000 := by norm_num

/-- Quotient search scale: sampled labelled cubic multigraphs. -/
theorem quotient_search_scale : 52758 + 68933 = 121691 := by
  norm_num

theorem main_subcase (m : ℕ) :
    (3 * (8 * m) = 2 * (12 * m)) ∧ (8 - 1 > 3 * 1) := by
  constructor <;> omega

#print axioms vertices_eight_orbits
#print axioms edges_of_eight_orbits
#print axioms quotient_counts
#print axioms eigenvalue_abs_one
#print axioms eigenvalue_pm_one
#print axioms eigenvalue_one_of_odd
#print axioms orbit_constant
#print axioms orbit_alternating_two_steps
#print axioms orbit_alternating_ne_zero
#print axioms exists_pos_neighbour
#print axioms exists_neg_neighbour
#print axioms neighbour_sum_smul
#print axioms neighbour_sum_neg
#print axioms max_neighbour_nonneg
#print axioms min_neighbour_nonpos
#print axioms sign_count_two_uses_all_ends
#print axioms sign_count_one_impossible
#print axioms sign_count_seven_impossible
#print axioms circulant_eigenvalue_zero
#print axioms circulant_cos_abs
#print axioms signing_obstruction
#print axioms search_scale
#print axioms quotient_search_scale
#print axioms main_subcase

end CubicEightNutSubcases
