import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `e-polygrid-steinitz`
(polynomial integer grid for convex realisations of 3-polytopes;
catalogue known `n^{O(log n)}` for triangulations claimed Dec 2026,
`2^{O(n)}` general).

Own explicit definitions only: integer points in a box, an abstract
integer determinant/volume, Euler/face counting arithmetic, and the
moment-curve coordinate bound.  The posed target is untouched: no
realisation construction, grid bound, or lower bound is formalised.
-/

open Finset

namespace SteinitzSubcases

/-- Integer points with each coordinate in `Finset.range (B+1)`. -/
def Box (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (B + 1)) ×ˢ ((range (B + 1)) ×ˢ (range (B + 1)))

theorem card_box (B : ℕ) : (Box B).card = (B + 1) ^ 3 := by
  simp [Box, pow_succ]; ring

/-- Distinct vertices in a `B`-box: counting lower bound shadow. -/
theorem card_le_box {V : Type*} [Fintype V] (B : ℕ) (p : V → ℕ × ℕ × ℕ)
    (hinj : Function.Injective p) (hmem : ∀ v, p v ∈ Box B) :
    Fintype.card V ≤ (B + 1) ^ 3 := by
  have h := Finset.card_le_card (s := Finset.univ.image p) (t := Box B)
    (by intro x hx; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem v)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_box] at h

theorem box_mono {B C : ℕ} (h : B ≤ C) : Box B ⊆ Box C := by
  intro x hx
  simp only [Box, mem_product, mem_range] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 (Nat.add_le_add_right h 1),
    lt_of_lt_of_le hx.2.1 (Nat.add_le_add_right h 1),
    lt_of_lt_of_le hx.2.2 (Nat.add_le_add_right h 1)⟩

/-- A nonzero integer determinant has absolute value at least one:
the lattice-tetrahedron volume `≥ 1/6` shadow. -/
theorem one_le_abs_det {d : ℤ} (h : d ≠ 0) : 1 ≤ |d| := Int.one_le_abs h

theorem volume_ge_of_det {d : ℤ} (h : d ≠ 0) : (1 : ℚ) / 6 ≤ |d| / 6 := by
  have := one_le_abs_det h
  have h2 : (1 : ℚ) ≤ |d| := by exact_mod_cast this
  linarith

/-- Convex combinations stay within coordinate bounds (one coordinate). -/
theorem convex_coord_le {ι : Type*} (s : Finset ι) (w x : ι → ℚ) (B : ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, x i ≤ B) : ∑ i ∈ s, w i * x i ≤ B := by
  calc ∑ i ∈ s, w i * x i ≤ ∑ i ∈ s, w i * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

theorem convex_coord_nonneg {ι : Type*} (s : Finset ι) (w x : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    0 ≤ ∑ i ∈ s, w i * x i :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)

/-- Euler + face-size arithmetic: `V - E + F = 2`, `3F ≤ 2E` gives
`E ≤ 3V - 6` (for `V ≥ 4`, in integer form `E + 6 ≤ 3V`). -/
theorem edges_le_of_euler {V E F : ℕ} (hEuler : V + F = E + 2)
    (hface : 3 * F ≤ 2 * E) (_hV : 4 ≤ V) : E + 6 ≤ 3 * V := by omega

theorem faces_le_of_euler {V E F : ℕ} (hEuler : V + F = E + 2)
    (hface : 3 * F ≤ 2 * E) (_hV : 4 ≤ V) : F + 4 ≤ 2 * V := by omega

/-- Minimum degree three (3-connected shadow): `3V ≤ 2E`. -/
theorem three_mul_le_of_min_degree {V E : ℕ} (h : 3 * V ≤ 2 * E) :
    3 * V ≤ 2 * E := h

theorem degree_sum_window {V E F : ℕ} (hEuler : V + F = E + 2)
    (hface : 3 * F ≤ 2 * E) (hdeg : 3 * V ≤ 2 * E) (hV : 4 ≤ V) :
    3 * V ≤ 2 * E ∧ E + 6 ≤ 3 * V := ⟨hdeg, edges_le_of_euler hEuler hface hV⟩

/-- Moment curve `(t, t², t³)`, `t < n`: coordinates bounded by `n³`,
a polynomial grid for that (simplicial) family only. -/
theorem moment_curve_le {t n : ℕ} (h : t < n) : t ^ 3 ≤ n ^ 3 :=
  Nat.pow_le_pow_left h.le 3

theorem moment_curve_lt {t n : ℕ} (h : t < n) (_hn : 0 < n) :
    t ^ 3 < n ^ 3 ∨ t = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Or.inr rfl
  · exact Or.inl (Nat.pow_lt_pow_left h (by norm_num))

/-- Polynomial bounds are monotone in `n` (fixed exponent shadow). -/
theorem poly_mono {m n k : ℕ} (h : m ≤ n) : m ^ k ≤ n ^ k :=
  Nat.pow_le_pow_left h k

/-- Translation by an integer vector preserves coordinate differences. -/
theorem translate_diff (a b c : ℤ) : (a + c) - (b + c) = a - b := by ring

/-- Scaling by a positive integer multiplies differences. -/
theorem scale_diff (a b c : ℤ) : c * a - c * b = c * (a - b) := by ring

theorem main_subcase {V E F B : ℕ} (hEuler : V + F = E + 2)
    (hface : 3 * F ≤ 2 * E) (hV : 4 ≤ V) :
    E + 6 ≤ 3 * V ∧ F + 4 ≤ 2 * V ∧ (Box B).card = (B + 1) ^ 3 :=
  ⟨edges_le_of_euler hEuler hface hV, faces_le_of_euler hEuler hface hV, card_box B⟩

#print axioms card_box
#print axioms card_le_box
#print axioms box_mono
#print axioms one_le_abs_det
#print axioms volume_ge_of_det
#print axioms convex_coord_le
#print axioms convex_coord_nonneg
#print axioms edges_le_of_euler
#print axioms faces_le_of_euler
#print axioms degree_sum_window
#print axioms moment_curve_le
#print axioms moment_curve_lt
#print axioms poly_mono
#print axioms translate_diff
#print axioms scale_diff
#print axioms main_subcase

end SteinitzSubcases
