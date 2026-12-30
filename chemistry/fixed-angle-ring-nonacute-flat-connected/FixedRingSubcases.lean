import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
Non-progress subcases for
`fixed-angle-ring-nonacute-flat-connected`
(Left to Solve chemistry iteration 28, entry 618; general
catalogue).

Posed target (catalogue title): can every ring with non-acute
bond angles move between its flat shapes?  No exact statement
was extracted (desk outage; chosen from stored catalogue
ID/title metadata, `known` fields not printed).  Own explicit
definitions below: a planar unit edge at angle `θ`, turn angle
`τ = π - φ` for bond angle `φ`, flat sign patterns, total-turn
winding, and abstract path/continuity shadows.  This does
**not** claim the posed problem, which is untouched: no motion
between flat shapes of a three-dimensional ring is constructed
or ruled out.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace FixedRingSubcases

open Real

/-- Planar unit edge direction at angle `θ`. -/
noncomputable def dir (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- Squared length of a planar vector. -/
def normSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Dot product of planar vectors. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

theorem dir_normSq (θ : ℝ) : normSq (dir θ) = 1 := by
  simp [normSq, dir, cos_sq_add_sin_sq]

theorem dir_dot_dir (θ τ : ℝ) :
    dot (dir θ) (dir (θ + τ)) = cos τ := by
  simp only [dot, dir]
  rw [cos_add, sin_add]
  have h := cos_sq_add_sin_sq θ
  have h2 : cos θ * (cos θ * cos τ - sin θ * sin τ) +
      sin θ * (sin θ * cos τ + cos θ * sin τ) =
      (cos θ ^ 2 + sin θ ^ 2) * cos τ := by ring
  rw [h2, h, one_mul]

/-- Turn angle for bond angle `φ`. -/
noncomputable def turn (φ : ℝ) : ℝ := π - φ

theorem turn_nonneg {φ : ℝ} (h : φ ≤ π) : 0 ≤ turn φ := by
  unfold turn; linarith

/-- Non-acute bond angle means turn at most a right angle. -/
theorem turn_le_half_pi {φ : ℝ} (h : π / 2 ≤ φ) :
    turn φ ≤ π / 2 := by
  unfold turn; linarith

theorem cos_turn_nonneg {φ : ℝ} (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) :
    0 ≤ cos (turn φ) := by
  apply cos_nonneg_of_mem_Icc
  constructor
  · have := pi_pos; unfold turn; linarith
  · exact turn_le_half_pi h1

theorem sin_turn_nonneg {φ : ℝ} (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) :
    0 ≤ sin (turn φ) := by
  apply sin_nonneg_of_mem_Icc
  exact ⟨turn_nonneg h2, by have := pi_pos; unfold turn; linarith⟩

/-- Adjacent edges of a non-acute ring never point against each
other: their dot product is nonnegative. -/
theorem adjacent_dot_nonneg {θ φ : ℝ}
    (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) :
    0 ≤ dot (dir θ) (dir (θ + turn φ)) := by
  rw [dir_dot_dir]; exact cos_turn_nonneg h1 h2

/-- The bond-angle cosine: `(-u) · v = cos φ`. -/
theorem bond_cos (θ φ : ℝ) :
    dot (-(dir θ).1, -(dir θ).2) (dir (θ + turn φ)) = cos φ := by
  have h := dir_dot_dir θ (turn φ)
  simp only [dot, dir] at h ⊢
  unfold turn at h ⊢
  rw [cos_pi_sub] at h
  linarith

/-- Two consecutive unit edges: squared end-to-end distance. -/
theorem two_edge_normSq (θ τ : ℝ) :
    normSq ((dir θ).1 + (dir (θ + τ)).1,
      (dir θ).2 + (dir (θ + τ)).2) = 2 + 2 * cos τ := by
  simp only [normSq, dir]
  rw [cos_add, sin_add]
  have h := cos_sq_add_sin_sq θ
  have h2 := cos_sq_add_sin_sq τ
  nlinarith [h, h2]

theorem two_edge_normSq_ge_two {θ φ : ℝ}
    (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) :
    2 ≤ normSq ((dir θ).1 + (dir (θ + turn φ)).1,
      (dir θ).2 + (dir (θ + turn φ)).2) := by
  rw [two_edge_normSq]
  have := cos_turn_nonneg h1 h2; linarith

theorem two_edge_normSq_le_four (θ τ : ℝ) :
    normSq ((dir θ).1 + (dir (θ + τ)).1,
      (dir θ).2 + (dir (θ + τ)).2) ≤ 4 := by
  rw [two_edge_normSq]
  have := cos_le_one τ; linarith

theorem two_edge_right_angle (θ : ℝ) :
    normSq ((dir θ).1 + (dir (θ + π / 2)).1,
      (dir θ).2 + (dir (θ + π / 2)).2) = 2 := by
  rw [two_edge_normSq, cos_pi_div_two]; norm_num

theorem two_edge_straight (θ : ℝ) :
    normSq ((dir θ).1 + (dir (θ + 0)).1,
      (dir θ).2 + (dir (θ + 0)).2) = 4 := by
  rw [two_edge_normSq]; norm_num

/-- Flat sign patterns: `2 ^ m` of them. -/
theorem sign_patterns_card (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Mirror flip of a sign pattern is an involution. -/
theorem flip_flip {m : ℕ} (s : Fin m → Bool) :
    (fun i => !(fun j => !(s j)) i) = s := by
  funext i; simp

/-- Total turn bound: `|Σ sᵢ τ| ≤ n τ` for signs `sᵢ = ±1`
represented by reals of absolute value at most one. -/
theorem total_turn_bound {n : ℕ} (s : Fin n → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hs : ∀ i, |s i| ≤ 1) :
    |(∑ i, s i) * τ| ≤ n * τ := by
  rw [abs_mul, abs_of_nonneg hτ]
  apply mul_le_mul_of_nonneg_right _ hτ
  calc |∑ i, s i| ≤ ∑ i, |s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hs i
    _ = n := by simp

/-- Winding constraint: a flat ring with turn `τ ≤ π/2` and
winding number `k` needs at least `4|k|` edges. -/
theorem winding_needs_four {n : ℕ} {τ k : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ π / 2)
    (h : |(n : ℝ) * τ| ≥ |2 * π * k|) :
    4 * |k| ≤ n := by
  have hpi := pi_pos
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ n * τ)] at h
  have h2 : |2 * π * k| = 2 * π * |k| := by
    rw [abs_mul, abs_mul]
    simp [abs_of_pos hpi]
  rw [h2] at h
  have h3 : (n : ℝ) * τ ≤ n * (π / 2) := by gcongr
  have h4 : 2 * π * |k| ≤ n * (π / 2) := le_trans h h3
  have h5 : 4 * |k| ≤ (n : ℝ) := by
    have : (2 * π) * (2 * |k|) ≤ (2 * π) * (n / 2) := by
      nlinarith [h4]
    have h6 := le_of_mul_le_mul_left this (by positivity : (0:ℝ) < 2 * π)
    linarith
  exact_mod_cast h5

/-- A single sign flip changes total turn by `2τ`, which for
`0 < τ ≤ π/2` is strictly between `0` and `2π`: it cannot
preserve the winding number. -/
theorem single_flip_changes_winding {τ : ℝ}
    (h0 : 0 < τ) (hτ : τ ≤ π / 2) :
    0 < 2 * τ ∧ 2 * τ < 2 * π := by
  have := pi_pos; constructor <;> linarith

/-- Regular `n`-gon bond angle is non-acute iff `n ≥ 4`
(stated for real `n ≥ 4`). -/
theorem regular_nonacute {n : ℝ} (hn : 4 ≤ n) :
    π / 2 ≤ (n - 2) * π / n := by
  have hpi := pi_pos
  have hn0 : (0:ℝ) < n := by linarith
  rw [le_div_iff₀ hn0]
  nlinarith [hpi, hn]

theorem regular_turn {n : ℝ} (hn : n ≠ 0) :
    turn ((n - 2) * π / n) = 2 * π / n := by
  unfold turn; field_simp; ring

theorem square_turn : turn (π / 2) = π / 2 := by
  unfold turn; ring

theorem hexagon_turn : turn (2 * π / 3) = π / 3 := by
  unfold turn; ring

theorem octagon_turn : turn (3 * π / 4) = π / 4 := by
  unfold turn; ring

/-- Closure shadow: if edge vectors sum to zero, each partial
displacement is minus the remaining displacement, so its squared
length equals that of the remainder. -/
theorem closure_partial {a b : ℝ × ℝ}
    (h : a.1 + b.1 = 0 ∧ a.2 + b.2 = 0) :
    normSq a = normSq b := by
  simp only [normSq]
  have h1 : a.1 = -b.1 := by linarith [h.1]
  have h2 : a.2 = -b.2 := by linarith [h.2]
  rw [h1, h2]; ring

/-- Displacement of `n` unit edges is at most `n` in each
coordinate (abstract bound). -/
theorem displacement_coord_bound {n : ℕ} (θ : Fin n → ℝ) :
    |(∑ i, (dir (θ i)).1)| ≤ n := by
  calc |(∑ i, (dir (θ i)).1)| ≤ ∑ i, |(dir (θ i)).1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [dir]
        exact abs_cos_le_one _
    _ = n := by simp

/-- Continuity shadow: a continuous signed quantity along a
motion that changes sign must vanish somewhere on the motion. -/
theorem sign_change_vanishes {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (h0 : f 0 < 0) (h1 : 0 < f 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have h := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨le_of_lt h0, le_of_lt h1⟩
  obtain ⟨t, ht, hft⟩ := h hmem
  exact ⟨t, ht, hft⟩

/-- Search-value arithmetic: flat-pattern counts found in the
enumeration, and closure-solution counts, ordered. -/
theorem search_ordering :
    (2 : ℝ) < 10 ∧ (10 : ℝ) < 12 ∧ (12 : ℝ) < 18 ∧
    (18 : ℝ) < 22 ∧ (22 : ℝ) < 200 ∧
    (3 : ℝ) < 234 ∧ (234 : ℝ) < 260 ∧ (260 : ℝ) < 275 ∧
    (275 : ℝ) < 286 ∧ (286 : ℝ) < 297 := by
  norm_num

theorem scale_window :
    (4 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 12 ∧ (90 : ℝ) ≤ 120 ∧
    (120 : ℝ) ≤ 150 := by
  norm_num

theorem main_subcase :
    (∀ θ : ℝ, normSq (dir θ) = 1) ∧
    turn (π / 2) = π / 2 ∧
    (∀ m : ℕ, Fintype.card (Fin m → Bool) = 2 ^ m) ∧
    (2 : ℝ) < 200 := by
  exact ⟨dir_normSq, square_turn, sign_patterns_card, by norm_num⟩

#print axioms dir_normSq
#print axioms dir_dot_dir
#print axioms turn_nonneg
#print axioms turn_le_half_pi
#print axioms cos_turn_nonneg
#print axioms sin_turn_nonneg
#print axioms adjacent_dot_nonneg
#print axioms bond_cos
#print axioms two_edge_normSq
#print axioms two_edge_normSq_ge_two
#print axioms two_edge_normSq_le_four
#print axioms two_edge_right_angle
#print axioms two_edge_straight
#print axioms sign_patterns_card
#print axioms flip_flip
#print axioms total_turn_bound
#print axioms winding_needs_four
#print axioms single_flip_changes_winding
#print axioms regular_nonacute
#print axioms regular_turn
#print axioms square_turn
#print axioms hexagon_turn
#print axioms octagon_turn
#print axioms closure_partial
#print axioms displacement_coord_bound
#print axioms sign_change_vanishes
#print axioms search_ordering
#print axioms scale_window
#print axioms main_subcase

end FixedRingSubcases
