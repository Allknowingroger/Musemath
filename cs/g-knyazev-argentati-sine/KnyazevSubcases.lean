import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# g-knyazev-argentati-sine — non-progress subcases (entry 555)

Own explicit definitions.  The posed question — whether changes
in Ritz values are bounded by sines of the principal angles times
the spectral spread, catalogue known true with the angle itself in
place of its sine (Massey et al.), the squared-sine version for an
invariant subspace proved in Dec 2026, the general sine version
open — is untouched; no proof and no counterexample is given here.

Proved shadows: a Rayleigh quotient written as a convex
combination of eigenvalues lies between their extremes; two values
in an interval differ by at most its length (the spread bound);
for an angle in `[0, π/2]`, `sin θ ^ 2 ≤ sin θ ≤ θ`, so a
squared-sine bound implies the sine bound, which implies the
angle bound, at any nonnegative spread; a zero angle forces
equality under any of these bounds; the exact two-by-two case
`diag(1, -1)` tilted by `sin θ = s` has Ritz value `1 - 2s^2`,
difference `2s^2 = spread * s^2`; `sin θ ^ 2 = 1 - cos θ ^ 2`;
shifting every eigenvalue by a constant shifts a convex
combination by the same constant and leaves the spread unchanged.
-/

namespace KnyazevSubcases

open Finset

/-- A convex combination of values in `[lo, hi]` lies in `[lo, hi]`
    (the Rayleigh-quotient shadow). -/
theorem convex_mem {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    {lo hi : ℝ} (hlo : ∀ i ∈ s, lo ≤ v i) (hhi : ∀ i ∈ s, v i ≤ hi) :
    lo ≤ ∑ i ∈ s, w i * v i ∧ ∑ i ∈ s, w i * v i ≤ hi := by
  constructor
  · calc lo = ∑ i ∈ s, w i * lo := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i ∈ s, w i * v i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i hi)
  · calc ∑ i ∈ s, w i * v i ≤ ∑ i ∈ s, w i * hi :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hhi i hi) (hw i hi)
      _ = hi := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Two values in an interval differ by at most its length. -/
theorem abs_sub_le_spread {a b lo hi : ℝ} (ha : lo ≤ a) (ha' : a ≤ hi)
    (hb : lo ≤ b) (hb' : b ≤ hi) : |a - b| ≤ hi - lo := by
  rw [abs_le]; constructor <;> linarith

/-- The spread of an interval containing a value is nonnegative
    when the interval is nonempty. -/
theorem spread_nonneg {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    0 ≤ hi - lo := by linarith

/-- For an angle in `[0, π/2]`, `sin θ ^ 2 ≤ sin θ`. -/
theorem sin_sq_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.sin θ ^ 2 ≤ Real.sin θ := by
  have hs0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  nlinarith

/-- For a nonnegative angle, `sin θ ≤ θ`. -/
theorem sin_le_angle {θ : ℝ} (h0 : 0 ≤ θ) : Real.sin θ ≤ θ :=
  Real.sin_le h0

/-- Bound hierarchy: a squared-sine bound implies the sine bound
    at any nonnegative spread. -/
theorem bound_sin_of_sq {d spread θ : ℝ} (hspread : 0 ≤ spread)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (h : d ≤ spread * Real.sin θ ^ 2) : d ≤ spread * Real.sin θ :=
  h.trans (mul_le_mul_of_nonneg_left (sin_sq_le_sin h0 h1) hspread)

/-- Bound hierarchy: a sine bound implies the angle bound at any
    nonnegative spread. -/
theorem bound_angle_of_sin {d spread θ : ℝ} (hspread : 0 ≤ spread)
    (h0 : 0 ≤ θ) (h : d ≤ spread * Real.sin θ) : d ≤ spread * θ :=
  h.trans (mul_le_mul_of_nonneg_left (sin_le_angle h0) hspread)

/-- A zero angle forces equality under the sine bound. -/
theorem eq_of_angle_zero {a b spread : ℝ}
    (h : |a - b| ≤ spread * Real.sin 0) : a = b := by
  simp at h
  exact sub_eq_zero.mp h

/-- Exact two-by-two case: `diag(1, -1)`, unit vector with
    `sin θ = s`, Ritz value `1 - 2s^2`, difference from the top
    eigenvalue `2s^2`, which is the spread `2` times `s^2`. -/
theorem two_by_two_exact (s : ℝ) :
    (1 : ℝ) - (1 - 2 * s ^ 2) = 2 * s ^ 2 ∧
    (1 : ℝ) - (1 - 2 * s ^ 2) = (1 - (-1)) * s ^ 2 := by
  constructor <;> ring

/-- The two-by-two difference also satisfies the sine bound when
    `0 ≤ s ≤ 1`. -/
theorem two_by_two_sin_bound {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    2 * s ^ 2 ≤ 2 * s := by nlinarith

/-- `sin θ ^ 2 = 1 - cos θ ^ 2` (principal-angle shadow). -/
theorem sin_sq_eq (θ : ℝ) : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  linarith

/-- Shifting every value by a constant shifts a convex
    combination by the same constant. -/
theorem convex_shift {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (c : ℝ)
    (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (v i + c) = (∑ i ∈ s, w i * v i) + c := by
  rw [Finset.sum_congr rfl (fun i _ => mul_add (w i) (v i) c),
    Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- Shifting both ends of an interval leaves its spread unchanged. -/
theorem spread_shift (lo hi c : ℝ) : (hi + c) - (lo + c) = hi - lo := by ring

/-- Scaling an interval by a nonnegative factor scales its spread. -/
theorem spread_smul {lo hi t : ℝ} (_ht : 0 ≤ t) :
    t * hi - t * lo = t * (hi - lo) := by ring

/-- Main subcase: the bound hierarchy and the exact two-by-two
    case, packaged. -/
theorem main_subcase {d spread θ : ℝ} (hspread : 0 ≤ spread)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (h : d ≤ spread * Real.sin θ ^ 2) (s : ℝ) :
    d ≤ spread * Real.sin θ ∧ d ≤ spread * θ ∧
    (1 : ℝ) - (1 - 2 * s ^ 2) = (1 - (-1)) * s ^ 2 :=
  ⟨bound_sin_of_sq hspread h0 h1 h,
   bound_angle_of_sin hspread h0 (bound_sin_of_sq hspread h0 h1 h),
   (two_by_two_exact s).2⟩

#print axioms convex_mem
#print axioms abs_sub_le_spread
#print axioms spread_nonneg
#print axioms sin_sq_le_sin
#print axioms sin_le_angle
#print axioms bound_sin_of_sq
#print axioms bound_angle_of_sin
#print axioms eq_of_angle_zero
#print axioms two_by_two_exact
#print axioms two_by_two_sin_bound
#print axioms sin_sq_eq
#print axioms convex_shift
#print axioms spread_shift
#print axioms spread_smul
#print axioms main_subcase

end KnyazevSubcases
