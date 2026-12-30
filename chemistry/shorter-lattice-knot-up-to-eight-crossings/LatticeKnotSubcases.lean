import Mathlib.Tactic

/-!
# Shorter lattice knot up to eight crossings: subcases

Own explicit definitions for the Left to Solve chemistry problem
`shorter-lattice-knot-up-to-eight-crossings`.  Elementary shadows
only: lattice points in `ℤ³`, unit axis steps, parity of a closed
lattice walk, axis step-count and bounding-box arithmetic,
diagram crossing/writhe/colouring arithmetic, and one explicit
26-step lattice polygon found by search (its knot determinant,
computed outside Lean, is 3; no knot type is proved here).  They
do not decide the posed problem: the record table, the knot types
in scope, and the exact lattice convention are unpinned here, and
no shorter-than-record example is claimed.
-/

namespace LatticeKnotSubcases

/-- A lattice point. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- One unit axis step. -/
def Step (a b : Pt) : Prop :=
  b = (a.1 + 1, a.2.1, a.2.2) ∨ b = (a.1 - 1, a.2.1, a.2.2) ∨
  b = (a.1, a.2.1 + 1, a.2.2) ∨ b = (a.1, a.2.1 - 1, a.2.2) ∨
  b = (a.1, a.2.1, a.2.2 + 1) ∨ b = (a.1, a.2.1, a.2.2 - 1)

/-- Manhattan distance. -/
def l1 (a b : Pt) : ℤ :=
  |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2|

/-- Bipartite colour of the cubic lattice. -/
def colour (a : Pt) : ℤ := a.1 + a.2.1 + a.2.2

theorem step_l1 {a b : Pt} (h : Step a b) : l1 b a = 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [l1]

theorem step_ne {a b : Pt} (h : Step a b) : a ≠ b := by
  intro hab
  have := step_l1 h
  rw [← hab] at this
  simp [l1] at this

theorem step_symm {a b : Pt} (h : Step a b) : Step b a := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))

theorem step_colour {a b : Pt} (h : Step a b) :
    colour b = colour a + 1 ∨ colour b = colour a - 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [colour] <;> omega

theorem step_colour_parity {a b : Pt} (h : Step a b) :
    Even (colour a) ↔ Odd (colour b) := by
  constructor
  · intro hh
    obtain ⟨k, hk⟩ := hh
    rcases step_colour h with h1 | h1 <;> rw [h1]
    · exact ⟨k, by omega⟩
    · exact ⟨k - 1, by omega⟩
  · intro hh
    obtain ⟨k, hk⟩ := hh
    rcases step_colour h with h1 | h1 <;> rw [h1] at hk
    · exact ⟨k, by omega⟩
    · exact ⟨k + 1, by omega⟩

/-- Colour along a walk: after `n` unit steps the colour has the
parity of the starting colour plus `n`. -/
theorem walk_colour_modEq (s : ℕ → ℤ)
    (h : ∀ i, s (i + 1) = s i + 1 ∨ s (i + 1) = s i - 1) (n : ℕ) :
    s n ≡ s 0 + n [ZMOD 2] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases h k with hk | hk <;> rw [hk]
    · push_cast
      rw [← add_assoc]
      exact ih.add_right 1
    · have h2 := ih.add_right (-1)
      have h3 : (s 0 + (k : ℤ)) + (-1) ≡ s 0 + (k + 1 : ℕ) [ZMOD 2] := by
        rw [Int.modEq_iff_dvd]
        use 1
        push_cast
        ring
      exact h2.trans h3

/-- A closed lattice walk has even length. -/
theorem closed_walk_even_length (s : ℕ → ℤ)
    (h : ∀ i, s (i + 1) = s i + 1 ∨ s (i + 1) = s i - 1)
    {n : ℕ} (hclosed : s n = s 0) : Even n := by
  have hmod := walk_colour_modEq s h n
  rw [hclosed] at hmod
  have : (n : ℤ) ≡ 0 [ZMOD 2] := by
    have h2 := hmod.symm.add_right (-s 0)
    simpa using h2
  rw [Int.modEq_zero_iff_dvd] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k.toNat, by omega⟩

/-- Axis step counts of a closed walk: opposite directions occur
equally often, so each axis uses an even number of steps. -/
theorem axis_steps_even {px nx : ℕ} (h : px = nx) : Even (px + nx) :=
  ⟨px, by omega⟩

/-- Hence twice the steps in one axis direction is at most the
total length. -/
theorem axis_extent_le {px nx py ny pz nz n : ℕ}
    (hx : px = nx) (hsum : px + nx + py + ny + pz + nz = n) :
    2 * px ≤ n := by omega

theorem total_length_even_of_axis_counts {px nx py ny pz nz n : ℕ}
    (hx : px = nx) (hy : py = ny) (hz : pz = nz)
    (hsum : px + nx + py + ny + pz + nz = n) : Even n :=
  ⟨px + py + pz, by omega⟩

/-- Bounding-box shadow: the three extents together are at most
three halves of the length. -/
theorem extents_sum_le {wx wy wz n : ℕ}
    (hx : 2 * wx ≤ n) (hy : 2 * wy ≤ n) (hz : 2 * wz ≤ n) :
    2 * (wx + wy + wz) ≤ 3 * n := by omega

/-- A polygon spanning all three axes needs steps in every axis
direction pair, so its length is at least six in this shadow. -/
theorem spanning_length_ge {px nx py ny pz nz n : ℕ}
    (hx : px = nx) (hy : py = ny) (hz : pz = nz)
    (hpx : 1 ≤ px) (hpy : 1 ≤ py) (hpz : 1 ≤ pz)
    (hsum : px + nx + py + ny + pz + nz = n) : 6 ≤ n := by omega

/-- Nonadjacent edge pairs bound the crossing count of a diagram
shadow: `2 * crossings ≤ n * (n - 3)` is the pair count. -/
theorem crossing_pairs_arithmetic {n : ℕ} (hn : 3 ≤ n) :
    n * (n - 3) + 3 * n = n * n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ m => simp [Nat.succ_mul]; ring

theorem crossings_le_eight_length_shadow {n c : ℕ}
    (hc : c ≤ 8) (hpair : 2 * c ≤ n * (n - 3)) (hn : n ≤ 5) :
    2 * c ≤ 10 := by
  interval_cases n <;> omega

/-- Writhe is bounded by the crossing count. -/
theorem writhe_le_crossings {p m : ℕ} :
    |(p : ℤ) - m| ≤ p + m := by
  rw [abs_le]
  constructor <;> omega

/-- Colouring relation at a crossing: the two under-arc colours
have the same parity. -/
theorem colouring_parity {ov u v : ℤ} (h : 2 * ov = u + v) :
    u ≡ v [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  use ov - u
  omega

theorem colouring_sum_even {ov u v : ℤ} (h : 2 * ov = u + v) :
    Even (u + v) := ⟨ov, by omega⟩

/-- Knot determinants in the search were odd (1, 3, 5). -/
theorem det_odd_shadow {d k : ℤ} (h : d = 2 * k + 1) : Odd d :=
  ⟨k, by omega⟩

/-- The explicit 26-step lattice polygon from the search
(determinant 3 outside Lean; knot type not proved here). -/
def trefoil26 : List Pt :=
  [(-1, -1, 1), (0, -1, 1), (1, -1, 1), (1, 0, 1), (1, 0, 0),
   (1, 1, 0), (1, 2, 0), (0, 2, 0), (-1, 2, 0), (-1, 2, 1),
   (-1, 1, 1), (-1, 0, 1), (0, 0, 1), (0, 0, 0), (0, -1, 0),
   (1, -1, 0), (2, -1, 0), (2, -1, 1), (2, 0, 1), (2, 1, 1),
   (1, 1, 1), (0, 1, 1), (0, 1, 0), (-1, 1, 0), (-1, 0, 0),
   (-1, -1, 0)]

instance (a b : Pt) : Decidable (Step a b) :=
  inferInstanceAs (Decidable (b = (a.1 + 1, a.2.1, a.2.2) ∨
    b = (a.1 - 1, a.2.1, a.2.2) ∨ b = (a.1, a.2.1 + 1, a.2.2) ∨
    b = (a.1, a.2.1 - 1, a.2.2) ∨ b = (a.1, a.2.1, a.2.2 + 1) ∨
    b = (a.1, a.2.1, a.2.2 - 1)))

/-- Boolean check that consecutive vertices, including the closing
step, are unit axis steps. -/
def adjacentSteps (l : List Pt) : Bool :=
  (l.zip (l.drop 1 ++ l.take 1)).all fun p => decide (Step p.1 p.2)

theorem trefoil26_length : trefoil26.length = 26 := by decide

theorem trefoil26_nodup : trefoil26.Nodup := by decide

theorem trefoil26_steps : adjacentSteps trefoil26 = true := by decide

theorem trefoil26_even_length : Even trefoil26.length := by
  rw [trefoil26_length]; exact ⟨13, rfl⟩

theorem trefoil26_box :
    trefoil26.all (fun p => decide (-1 ≤ p.1 ∧ p.1 ≤ 2 ∧
      -1 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1)) = true := by
  decide

/-- Self-avoiding polygon counts from the enumeration (first step
fixed to `+x`), lengths 4 to 18. -/
theorem sap_counts_sum :
    2 + 6 + 22 + 86 + 332 + 1306 + 5114 + 21706 = 28574 := by
  norm_num

theorem sap_counts_growing :
    2 < 6 ∧ 6 < 22 ∧ 22 < 86 ∧ 86 < 332 ∧ 332 < 1306 ∧
    1306 < 5114 ∧ 5114 < 21706 := by norm_num

/-- Search scale arithmetic: the found trefoil polygon has length
26, above the enumerated range and above 24; the cinquefoil and
`T(3,4)` polygons found had lengths 66 and 76.  No record is
claimed beaten. -/
theorem search_scale :
    18 < 24 ∧ 24 < 26 ∧ Even 26 ∧ Even 66 ∧ Even 76 ∧
    26 < 66 ∧ 66 < 76 := by norm_num

theorem main_subcase :
    (∀ a b : Pt, Step a b → l1 b a = 1 ∧ a ≠ b ∧ Step b a) ∧
    trefoil26.length = 26 ∧ trefoil26.Nodup ∧
    adjacentSteps trefoil26 = true ∧ Even trefoil26.length := by
  refine ⟨fun a b h => ⟨step_l1 h, step_ne h, step_symm h⟩,
    trefoil26_length, trefoil26_nodup, trefoil26_steps,
    trefoil26_even_length⟩

#print axioms step_l1
#print axioms step_ne
#print axioms step_symm
#print axioms step_colour
#print axioms step_colour_parity
#print axioms walk_colour_modEq
#print axioms closed_walk_even_length
#print axioms axis_steps_even
#print axioms axis_extent_le
#print axioms total_length_even_of_axis_counts
#print axioms extents_sum_le
#print axioms spanning_length_ge
#print axioms crossing_pairs_arithmetic
#print axioms crossings_le_eight_length_shadow
#print axioms writhe_le_crossings
#print axioms colouring_parity
#print axioms colouring_sum_even
#print axioms det_odd_shadow
#print axioms trefoil26_length
#print axioms trefoil26_nodup
#print axioms trefoil26_steps
#print axioms trefoil26_even_length
#print axioms trefoil26_box
#print axioms sap_counts_sum
#print axioms sap_counts_growing
#print axioms search_scale
#print axioms main_subcase

end LatticeKnotSubcases
