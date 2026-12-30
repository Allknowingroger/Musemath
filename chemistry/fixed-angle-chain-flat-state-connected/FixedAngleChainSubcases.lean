import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Non-progress subcases for `fixed-angle-chain-flat-state-connected`
(Left to Solve chemistry iteration 16, entry 606).

Own explicit definitions: planar unit directions `dir θ`, turn angle
`τ = π - φ` for bond angle `φ`, flat sign patterns as functions
`Fin m → Bool`, and lifted dihedral interpolation.  This does
**not** claim the posed problem (whether every fixed-angle chain can
move between any two of its flat shapes; catalogue metadata: true
when all angles are at least 90 degrees, when all angles are equal
and acute, for unit edges with all angles in (60, 150) degrees, and
when a planar monotone configuration exists), which is untouched.
-/

namespace FixedAngleChainSubcases

/-- Planar unit direction at angle `θ`. -/
noncomputable def dir (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Turn angle for bond angle `φ`: consecutive edge directions
differ by `π - φ`. -/
noncomputable def turn (φ : ℝ) : ℝ := Real.pi - φ

theorem dir_norm_sq (θ : ℝ) :
    (dir θ).1 ^ 2 + (dir θ).2 ^ 2 = 1 := by
  unfold dir
  exact Real.cos_sq_add_sin_sq θ

theorem dir_dot (θ φ : ℝ) :
    (dir θ).1 * (dir φ).1 + (dir θ).2 * (dir φ).2
      = Real.cos (θ - φ) := by
  unfold dir
  rw [Real.cos_sub]

theorem dir_zero : dir 0 = (1, 0) := by
  unfold dir
  simp

theorem dir_pi : dir Real.pi = (-1, 0) := by
  unfold dir
  simp [Real.cos_pi, Real.sin_pi]

/-- Reflection of a flat shape negates direction angles. -/
theorem dir_neg (θ : ℝ) : dir (-θ) = ((dir θ).1, -(dir θ).2) := by
  unfold dir
  simp [Real.cos_neg, Real.sin_neg]

theorem turn_of_right : turn (Real.pi / 2) = Real.pi / 2 := by
  unfold turn; ring

theorem turn_straight : turn Real.pi = 0 := by
  unfold turn; ring

theorem turn_folded : turn 0 = Real.pi := by
  unfold turn; ring

/-- The catalogue unit-edge window (60, 150) degrees, in radians,
is the turn window (π/6, 2π/3). -/
theorem turn_window {φ : ℝ}
    (h : Real.pi / 3 < φ ∧ φ < 5 * Real.pi / 6) :
    Real.pi / 6 < turn φ ∧ turn φ < 2 * Real.pi / 3 := by
  unfold turn
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- An acute bond angle means an obtuse turn, with negative cosine:
consecutive edges point partly backwards against each other. -/
theorem acute_turn_cos_neg {φ : ℝ} (h0 : 0 < φ)
    (h : φ < Real.pi / 2) : Real.cos (turn φ) < 0 := by
  unfold turn
  rw [Real.cos_pi_sub]
  have : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  linarith

/-- A non-acute bond angle (the catalogue's proved regime) means a
non-obtuse turn, with nonnegative cosine. -/
theorem nonacute_turn_cos_nonneg {φ : ℝ}
    (h : Real.pi / 2 ≤ φ) (hπ : φ ≤ Real.pi) :
    0 ≤ Real.cos (turn φ) := by
  unfold turn
  rw [Real.cos_pi_sub]
  have : Real.cos φ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
  linarith

/-- Flat sign patterns: one bend sign per interior vertex. -/
theorem sign_patterns_card (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Flipping every bend sign (mirror image) is an involution on
flat sign patterns. -/
theorem flip_flip {m : ℕ} (s : Fin m → Bool) :
    (fun i => !(fun j => !s j) i) = s := by
  funext i
  simp

/-- End-to-end displacement of a chain of unit edges is at most the
number of edges, in any normed space. -/
theorem displacement_le {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (u : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i, u i‖ ≤ n := by
  calc ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ := norm_sum_le _ _
    _ = n := by simp [hu]

/-- Two unit edges with turn cosine `c` have squared end-to-end
distance `2 + 2c`. -/
theorem two_edge_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ ^ 2 = 2 + 2 * @inner ℝ E _ u v := by
  rw [norm_add_sq_real, hu, hv]
  ring

/-- Straight two-edge chain: end-to-end distance 2. -/
theorem two_edge_straight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E} (hu : ‖u‖ = 1) : ‖u + u‖ = 2 := by
  rw [← two_smul ℝ u, norm_smul, hu]
  norm_num

/-- Folded two-edge chain: end-to-end distance 0. -/
theorem two_edge_folded {E : Type*} [NormedAddCommGroup E]
    (u : E) : ‖u + (-u)‖ = 0 := by simp

/-- Zigzag pair: directions at angles `α` and `-α` displace
horizontally by `2 cos α` and not at all vertically. -/
theorem zigzag_pair (α : ℝ) :
    (dir α).1 + (dir (-α)).1 = 2 * Real.cos α
      ∧ (dir α).2 + (dir (-α)).2 = 0 := by
  unfold dir
  simp [Real.cos_neg, Real.sin_neg]
  ring

/-- Arc pair: directions at angles `0` and `τ` displace by
`(1 + cos τ, sin τ)`. -/
theorem arc_pair (τ : ℝ) :
    (dir 0).1 + (dir τ).1 = 1 + Real.cos τ
      ∧ (dir 0).2 + (dir τ).2 = Real.sin τ := by
  unfold dir
  simp

/-- Lifted dihedral interpolation: any two lifted dihedral vectors
are joined by a segment, with the stated endpoints.  (Ignoring
self-intersection, this is why the obstruction is collision, not
the dihedral torus.) -/
theorem dihedral_segment_endpoints {m : ℕ} (x y : Fin m → ℝ) :
    (fun i => (1 - (0 : ℝ)) * x i + 0 * y i) = x
      ∧ (fun i => (1 - (1 : ℝ)) * x i + 1 * y i) = y := by
  constructor <;> funext i <;> simp

theorem dihedral_segment_continuous {m : ℕ} (x y : Fin m → ℝ)
    (i : Fin m) :
    Continuous fun t : ℝ => (1 - t) * x i + t * y i := by
  continuity

/-- Equal-angle zigzag with bond angle `φ` advances by
`2 cos ((π - φ) / 2) = 2 sin (φ / 2)` per pair of edges. -/
theorem zigzag_advance (φ : ℝ) :
    2 * Real.cos ((Real.pi - φ) / 2) = 2 * Real.sin (φ / 2) := by
  have h : (Real.pi - φ) / 2 = Real.pi / 2 - φ / 2 := by ring
  rw [h, Real.cos_pi_div_two_sub]

theorem scale_window :
    Fintype.card (Fin 8 → Bool) = 256
      ∧ (60 : ℝ) < 90 ∧ (90 : ℝ) < 150
      ∧ (150 : ℝ) - 60 = 90 ∧ 2 ^ 10 = 1024 := by
  refine ⟨by simp, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main_subcase :
    (∀ θ : ℝ, (dir θ).1 ^ 2 + (dir θ).2 ^ 2 = 1)
      ∧ (∀ m : ℕ, Fintype.card (Fin m → Bool) = 2 ^ m)
      ∧ turn Real.pi = 0
      ∧ Fintype.card (Fin 8 → Bool) = 256 := by
  exact ⟨dir_norm_sq, sign_patterns_card, turn_straight, by simp⟩

#print axioms dir_norm_sq
#print axioms dir_dot
#print axioms dir_zero
#print axioms dir_pi
#print axioms dir_neg
#print axioms turn_of_right
#print axioms turn_straight
#print axioms turn_folded
#print axioms turn_window
#print axioms acute_turn_cos_neg
#print axioms nonacute_turn_cos_nonneg
#print axioms sign_patterns_card
#print axioms flip_flip
#print axioms displacement_le
#print axioms two_edge_sq
#print axioms two_edge_straight
#print axioms two_edge_folded
#print axioms zigzag_pair
#print axioms arc_pair
#print axioms dihedral_segment_endpoints
#print axioms dihedral_segment_continuous
#print axioms zigzag_advance
#print axioms scale_window
#print axioms main_subcase

end FixedAngleChainSubcases
