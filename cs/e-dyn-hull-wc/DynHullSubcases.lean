import Mathlib.Tactic
import Mathlib.Analysis.Convex.Extreme

/-!
Non-progress subcases for `e-dyn-hull-wc`, under own explicit
definitions.  The posed question -- a fully dynamic planar
convex hull with worst-case `O(log n)` update time (catalogue
known: amortised `O(log n)`, Brodal--Jacob 2002) -- is
untouched.  No data structure, update bound or lower bound is
proved.  What is proved is only the elementary calculus around
it: the hull contains its points and is monotone and
idempotent, inserting a point already in the hull changes
nothing, deleting points only shrinks the hull, extreme points
of a hull lie among the original points (so a finite point set
has at most as many hull vertices as points), segments and
midpoints of hull points stay in the hull, a linear functional
on a nonempty finite set attains its maximum at a point of the
set, the hull of two
points is their segment, and logarithmic scale
arithmetic.
-/

namespace DynHullSubcases

open Finset

abbrev Pt := Fin 2 → ℝ

/-- The (static) convex hull of a point set. -/
def hull (s : Set Pt) : Set Pt := convexHull ℝ s

theorem subset_hull (s : Set Pt) : s ⊆ hull s :=
  subset_convexHull ℝ s

theorem hull_mono {s t : Set Pt} (h : s ⊆ t) : hull s ⊆ hull t :=
  convexHull_mono h

theorem hull_convex (s : Set Pt) : Convex ℝ (hull s) :=
  convex_convexHull ℝ s

theorem hull_hull (s : Set Pt) : hull (hull s) = hull s :=
  (hull_convex s).convexHull_eq

theorem hull_empty : hull (∅ : Set Pt) = ∅ :=
  convexHull_empty

theorem hull_singleton (x : Pt) : hull {x} = {x} := by
  exact (convex_singleton x).convexHull_eq

/-- Inserting a point already in the hull changes nothing:
the cheapest possible dynamic update. -/
theorem hull_insert_of_mem {s : Set Pt} {x : Pt} (hx : x ∈ hull s) :
    hull (insert x s) = hull s := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (hull_convex s)
    intro y hy
    rcases hy with rfl | hy
    · exact hx
    · exact subset_hull s hy
  · exact hull_mono (Set.subset_insert x s)

/-- Inserting any point can only grow the hull. -/
theorem hull_le_hull_insert (s : Set Pt) (x : Pt) :
    hull s ⊆ hull (insert x s) :=
  hull_mono (Set.subset_insert x s)

/-- Deleting a point can only shrink the hull. -/
theorem hull_diff_le (s : Set Pt) (x : Pt) :
    hull (s \ {x}) ⊆ hull s :=
  hull_mono Set.sdiff_subset

/-- Deleting a point outside the set changes nothing. -/
theorem hull_diff_of_not_mem {s : Set Pt} {x : Pt} (hx : x ∉ s) :
    hull (s \ {x}) = hull s := by
  rw [Set.sdiff_singleton_eq_self hx]

/-- Extreme points (hull vertices) of a hull lie among the
original points. -/
theorem extreme_subset (s : Set Pt) :
    (hull s).extremePoints ℝ ⊆ s :=
  extremePoints_convexHull_subset

/-- A finite point set has at most as many hull vertices as
points. -/
theorem card_extreme_le (s : Finset Pt) :
    ((hull (s : Set Pt)).extremePoints ℝ).ncard ≤ s.card := by
  calc ((hull (s : Set Pt)).extremePoints ℝ).ncard
      ≤ (s : Set Pt).ncard :=
        Set.ncard_le_ncard (extreme_subset (s : Set Pt))
          (Set.toFinite (s : Set Pt))
    _ = s.card := by simp

theorem segment_subset_hull {s : Set Pt} {x y : Pt}
    (hx : x ∈ s) (hy : y ∈ s) : segment ℝ x y ⊆ hull s :=
  segment_subset_convexHull hx hy

theorem midpoint_mem_hull {s : Set Pt} {x y : Pt}
    (hx : x ∈ hull s) (hy : y ∈ hull s) :
    (2 : ℝ)⁻¹ • (x + y) ∈ hull s := by
  have h := (hull_convex s).segment_subset hx hy
  apply h
  refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [smul_add]

/-- A linear functional on a nonempty finite point set attains
its maximum at a point of the set (support-point shadow). -/
theorem exists_max_mem {s : Finset Pt} (hs : s.Nonempty)
    (f : Pt → ℝ) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image f hs
  exact ⟨x, hx, fun y hy => hmax y hy⟩

/-- The hull of two points is the segment between them. -/
theorem hull_pair (x y : Pt) : hull {x, y} = segment ℝ x y :=
  convexHull_pair x y

/-- Logarithmic scale: `log₂ n` steps suffice to name one of
`n` positions, in the crude form `n ≤ 2 ^ k → k` bits. -/
theorem scale_window : ∀ k : ℕ, 10 ≤ k → k ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
        _ < 2 * 2 ^ n := by linarith [ih]
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

theorem main_subcase :
    (∀ s : Set Pt, s ⊆ hull s) ∧
    (∀ s : Set Pt, hull (hull s) = hull s) ∧
    (∀ (s : Set Pt) (x : Pt), x ∈ hull s → hull (insert x s) = hull s) ∧
    (∀ s : Set Pt, (hull s).extremePoints ℝ ⊆ s) :=
  ⟨subset_hull, hull_hull, fun _ _ hx => hull_insert_of_mem hx,
    extreme_subset⟩

#print axioms subset_hull
#print axioms hull_mono
#print axioms hull_convex
#print axioms hull_hull
#print axioms hull_empty
#print axioms hull_singleton
#print axioms hull_insert_of_mem
#print axioms hull_le_hull_insert
#print axioms hull_diff_le
#print axioms hull_diff_of_not_mem
#print axioms extreme_subset
#print axioms card_extreme_le
#print axioms segment_subset_hull
#print axioms midpoint_mem_hull
#print axioms exists_max_mem
#print axioms hull_pair
#print axioms scale_window
#print axioms main_subcase

end DynHullSubcases
