import Mathlib.Tactic

/-!
# Worst-case dilation of minimum-dilation triangulations — subcases

Stated problem: for a finite planar point set `P`, let `δ(P)` be the
least dilation (maximum over pairs of shortest-path length divided by
Euclidean distance) of a triangulation of `P`; determine
`δ* = sup_P δ(P)`.  Known: `1.44116 ≤ δ* ≤ 1.5949` in general, and
`δ ≤ 1.4482` for points on a circle.  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target: no
better lower bound and no general upper bound below `1.5949` is given.

What is proved is the elementary landscape.  Every polygonal path from
`x` to `y` costs at least the direct distance `dist x y`, so dilation
is always at least `1` at positive distance; a direct edge realises
ratio exactly `1`.  Adding edges can only shorten paths.  Dilation is
invariant under translation and negation, and path costs and distances
scale by the same factor under dilation of the plane, so ratios are
scale-invariant.  A path of `k` edges each of length at most `L` costs
at most `k * L`.  Among finitely many candidate triangulations a
minimum-dilation one exists.  The square already forces dilation
`√2`: the pair not joined by the chosen diagonal must travel two sides
against a diagonal of length `√2` times the side.

Genuine attempt (side probes, not formalised, dilation103_search.py):
fan/Delaunay dilation of regular `n`-gons was computed up to `n = 128`
(fan `1.470215` at `n = 84`, `1.482887` at `n = 100`); exact minima
over all triangulations of regular `n`-gons for `n ≤ 12` reach only
`1.414214` (`n = 4, 8, 12`); diagonal-flip local search from the fan
improves regular `24`-gons to `1.425882` and `32`-gons to `1.439948`
but stalls at the fan for `48`-gons; Delaunay dilation on random point
sets averaged `1.3742` (max `1.4411`) at `n = 200`, and perturbing the
regular `84`-gon raised Delaunay dilation rather than lowering the
minimum.  No lower-bound family above the regular `84`-gon value and
no general upper-bound argument below `1.5949` was found.

Disclosure: the all-of-GitHub exact search found variant proof paths
`proofs/e-worst-case-triangulation-dilation.R1.H1.lean` and
`.R1.H2.lean` upstream (path metadata only; no bodies read, nothing
used or copied), so this is crowded at variant level upstream and
Musemath-only regardless.
-/

namespace DilationSubcases

open Finset

/-- Cost of a polygonal path through a list of points in a metric
space: the sum of consecutive distances. -/
def pathCost {α : Type*} [PseudoMetricSpace α] : List α → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => dist x y + pathCost (y :: rest)

theorem pathCost_nil {α : Type*} [PseudoMetricSpace α] :
    pathCost ([] : List α) = 0 := rfl

theorem pathCost_singleton {α : Type*} [PseudoMetricSpace α] (x : α) :
    pathCost [x] = 0 := rfl

theorem pathCost_pair {α : Type*} [PseudoMetricSpace α] (x y : α) :
    pathCost [x, y] = dist x y := by simp [pathCost]

theorem pathCost_cons_cons {α : Type*} [PseudoMetricSpace α]
    (x y : α) (rest : List α) :
    pathCost (x :: y :: rest) = dist x y + pathCost (y :: rest) := rfl

theorem pathCost_nonneg {α : Type*} [PseudoMetricSpace α] :
    ∀ l : List α, 0 ≤ pathCost l
  | [] => le_refl 0
  | [_] => le_refl 0
  | x :: y :: rest => add_nonneg (@dist_nonneg α _ x y) (pathCost_nonneg (y :: rest))

/-- Every polygonal path from `x` to `y` costs at least the direct
distance: dilation is at least `1`. -/
theorem dist_le_pathCost {α : Type*} [PseudoMetricSpace α] :
    ∀ (rest : List α) (x y : α),
      dist x y ≤ pathCost (x :: rest ++ [y])
  | [], x, y => by simp [pathCost]
  | z :: rest, x, y => by
      have ih := dist_le_pathCost rest z y
      have hcost : pathCost (x :: (z :: rest) ++ [y])
          = dist x z + pathCost (z :: rest ++ [y]) := rfl
      rw [hcost]
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ dist x z + pathCost (z :: rest ++ [y]) := by linarith

/-- Ratio form: at positive distance, path cost over direct distance
is at least `1`. -/
theorem one_le_ratio {α : Type*} [PseudoMetricSpace α] {x y : α}
    (hxy : 0 < dist x y) {c : ℝ} (hc : dist x y ≤ c) :
    1 ≤ c / dist x y := by
  rw [le_div_iff₀ hxy]
  simpa using hc

/-- A direct edge realises dilation exactly `1` for its pair. -/
theorem ratio_pair {α : Type*} [PseudoMetricSpace α] {x y : α}
    (hxy : dist x y ≠ 0) :
    pathCost [x, y] / dist x y = 1 := by
  rw [pathCost_pair, div_self hxy]

/-- Adding edges preserves the existence of a path with the same cost:
paths are monotone in the edge relation. -/
theorem chain_mono {α : Type*} {E E' : α → α → Prop}
    (h : ∀ a b, E a b → E' a b) {l : List α}
    (hl : l.IsChain E) : l.IsChain E' :=
  hl.imp h

/-- A path of `k` edges each of length at most `L` costs at most
`k * L`, where `k + 1` is the number of listed points. -/
theorem pathCost_le {α : Type*} [PseudoMetricSpace α] {L : ℝ}
    (hL : 0 ≤ L) : ∀ l : List α,
      (∀ x ∈ l, ∀ y ∈ l, dist x y ≤ L) →
      pathCost l ≤ (l.length - 1 : ℕ) * L
  | [], _ => by simp [pathCost]
  | [_], _ => by simp [pathCost]
  | x :: y :: rest, h => by
      have hxy : dist x y ≤ L :=
        h x (by simp) y (by simp)
      have htail := pathCost_le hL (y :: rest)
        (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))
      rw [pathCost_cons_cons]
      have hlen : ((x :: y :: rest).length - 1 : ℕ)
          = ((y :: rest).length - 1 : ℕ) + 1 := by
        simp
      rw [hlen]
      push_cast
      linarith

/-- Translation invariance of distances in a normed space, hence of
every path cost and dilation ratio. -/
theorem dist_add_add {E : Type*} [SeminormedAddCommGroup E]
    (v x y : E) : dist (v + x) (v + y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel_nf

theorem dist_neg_neg {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : dist (-x) (-y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, show -x - -y = -(x - y) by abel,
    norm_neg]

/-- Scaling: distances, hence path costs, scale by `|c|`, so dilation
ratios are scale-invariant. -/
theorem dist_smul_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (x y : E) :
    dist (c • x) (c • y) = |c| * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]

theorem ratio_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) {x y : E}
    (hxy : dist x y ≠ 0) :
    dist (c • x) (c • y) / dist (c • x) (c • y) = 1 := by
  apply div_self
  rw [dist_smul_smul]
  exact mul_ne_zero (abs_ne_zero.mpr hc) hxy

/-- Among finitely many candidate triangulations, a minimum-dilation
one exists. -/
theorem exists_min_dilation {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (δ : ι → ℝ) : ∃ i ∈ s, ∀ j ∈ s, δ i ≤ δ j := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image δ hs
  exact ⟨i, hi, fun j hj => hmin j hj⟩

/-- If every point set admits a triangulation of dilation at most `C`,
then the worst-case constant, as a supremum, is at most `C`. -/
theorem csSup_le_of_forall_le {s : Set ℝ} {C : ℝ} (hs : s.Nonempty)
    (h : ∀ r ∈ s, r ≤ C) : sSup s ≤ C :=
  csSup_le hs h

/-- The square forces dilation `√2`: two unit sides against a diagonal
of length `√2`. -/
theorem square_ratio : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
  exact (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm

theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- A two-edge path through a midpoint on the segment has dilation
exactly `1`: collinear intermediate points never hurt. -/
theorem midpoint_path {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) :
    pathCost [x, (2 : ℝ)⁻¹ • (x + y), y] = dist x y := by
  rw [pathCost_cons_cons, pathCost_pair]
  have h1 : dist x ((2 : ℝ)⁻¹ • (x + y)) = (2 : ℝ)⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have : x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) := by
      module
    rw [this, norm_smul, Real.norm_eq_abs]
    norm_num
  have h2 : dist ((2 : ℝ)⁻¹ • (x + y)) y = (2 : ℝ)⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have : (2 : ℝ)⁻¹ • (x + y) - y = (2 : ℝ)⁻¹ • (x - y) := by
      module
    rw [this, norm_smul, Real.norm_eq_abs]
    norm_num
  rw [h1, h2]
  ring

theorem main_subcase {α : Type*} [PseudoMetricSpace α] {x y : α}
    (hxy : 0 < dist x y) :
    1 ≤ pathCost [x, y] / dist x y ∧
    pathCost [x, y] / dist x y = 1 ∧
    (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 :=
  ⟨one_le_ratio hxy (by rw [pathCost_pair]),
   ratio_pair (ne_of_gt hxy), sqrt_two_bounds⟩

#print axioms dist_le_pathCost
#print axioms one_le_ratio
#print axioms ratio_pair
#print axioms chain_mono
#print axioms pathCost_le
#print axioms dist_add_add
#print axioms dist_smul_smul
#print axioms exists_min_dilation
#print axioms csSup_le_of_forall_le
#print axioms square_ratio
#print axioms sqrt_two_bounds
#print axioms midpoint_path
#print axioms main_subcase

end DilationSubcases
