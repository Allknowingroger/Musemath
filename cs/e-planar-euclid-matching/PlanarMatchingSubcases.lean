import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `e-planar-euclid-matching`, under own
explicit definitions.  The posed question -- exact
minimum-weight Euclidean perfect matching in the plane in
near-linear time (catalogue known: `Õ(n ^ (3/2))` exact) -- is
untouched.  What is proved here is only the elementary calculus
around it: an optimal matching exists, nearest-neighbour and
diameter bounds sandwich the optimum, cost is translation
invariant and scales, crossing pairs can be uncrossed without
increasing cost (the exchange shadow behind non-crossing
optima), on a line the adjacent pairing of four ordered points
is cheapest, cost is stable under small perturbations, and the
cheapest of the three pairings of four points is at most a third
of the sum of all six pairwise distances.
-/

namespace PlanarMatchingSubcases

open Finset

variable {n : ℕ}

/-- Points in the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- A perfect matching, as a fixed-point-free involution on the
point indices. -/
def IsMatching (σ : Fin n → Fin n) : Prop :=
  Function.Involutive σ ∧ ∀ i, σ i ≠ i

/-- Matching cost: half the sum over points of the distance to
the partner (each pair counted twice). -/
noncomputable def cost (p : Fin n → Pt) (σ : Fin n → Fin n) : ℝ :=
  (∑ i, dist (p i) (p (σ i))) / 2

theorem cost_nonneg (p : Fin n → Pt) (σ : Fin n → Fin n) :
    0 ≤ cost p σ := by
  unfold cost
  positivity

/-- An optimal matching exists, given that one matching exists:
there are only finitely many index maps. -/
theorem exists_optimal (p : Fin n → Pt)
    (h : ∃ σ : Fin n → Fin n, IsMatching σ) :
    ∃ σ, IsMatching σ ∧ ∀ τ, IsMatching τ → cost p σ ≤ cost p τ := by
  obtain ⟨σ₀, hσ₀⟩ := h
  classical
  let S : Finset (Fin n → Fin n) :=
    Finset.univ.filter (fun σ => IsMatching σ)
  have hne : S.Nonempty := ⟨σ₀, by simp [S, hσ₀]⟩
  obtain ⟨σ, hσS, hmin⟩ :=
    S.exists_min_image (fun σ => cost p σ) hne
  refine ⟨σ, (by simpa [S] using hσS), fun τ hτ => ?_⟩
  exact hmin τ (by simp [S, hτ])

/-- Nearest-neighbour lower bound: if `nn i` lower-bounds the
distance from `i` to its partner for every `i`, then half the
sum of the `nn i` lower-bounds the cost. -/
theorem sum_nn_le_cost (p : Fin n → Pt) (σ : Fin n → Fin n)
    (nn : Fin n → ℝ) (h : ∀ i, nn i ≤ dist (p i) (p (σ i))) :
    (∑ i, nn i) / 2 ≤ cost p σ := by
  unfold cost
  have hsum : (∑ i, nn i) ≤ ∑ i, dist (p i) (p (σ i)) :=
    Finset.sum_le_sum (fun i _ => h i)
  linarith

/-- Diameter upper bound: if every partner distance is at most
`D`, the cost is at most `n * D / 2`. -/
theorem cost_le_card_mul (p : Fin n → Pt) (σ : Fin n → Fin n)
    (D : ℝ) (h : ∀ i, dist (p i) (p (σ i)) ≤ D) :
    cost p σ ≤ n * D / 2 := by
  unfold cost
  have h1 : (∑ i, dist (p i) (p (σ i))) ≤ ∑ _i : Fin n, D :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  linarith

/-- Translation invariance of cost. -/
theorem cost_translate (p : Fin n → Pt) (σ : Fin n → Fin n)
    (v : Pt) :
    cost (fun i => p i + v) σ = cost p σ := by
  unfold cost
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_add_right]

/-- Scaling of cost. -/
theorem cost_smul (p : Fin n → Pt) (σ : Fin n → Fin n)
    (s : ℝ) :
    cost (fun i => s • p i) σ = |s| * cost p σ := by
  unfold cost
  have hsum : (∑ i, dist (s • p i) (s • p (σ i))) =
      |s| * ∑ i, dist (p i) (p (σ i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      ← dist_eq_norm]
  rw [hsum]; ring

/-- Uncrossing shadow: if a point `x` lies on both segments
`a--c` and `b--d` (in the distance sense), then the uncrossed
pairings `a--b, c--d` and `a--d, c--b` each cost no more than
the crossed pairing `a--c, b--d`. -/
theorem uncross_le (a b c d x : Pt)
    (hac : dist a x + dist x c = dist a c)
    (hbd : dist b x + dist x d = dist b d) :
    dist a b + dist c d ≤ dist a c + dist b d ∧
    dist a d + dist c b ≤ dist a c + dist b d := by
  constructor
  · have h1 : dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
    have h2 : dist c d ≤ dist c x + dist x d := dist_triangle _ _ _
    rw [dist_comm x b] at h1
    rw [dist_comm c x] at h2
    linarith
  · have h1 : dist a d ≤ dist a x + dist x d := dist_triangle _ _ _
    have h2 : dist c b ≤ dist c x + dist x b := dist_triangle _ _ _
    rw [dist_comm c x, dist_comm x b] at h2
    linarith

/-- On a line, the adjacent pairing of four ordered points is
cheapest of the three pairings. -/
theorem line_adjacent_le {a b c d : ℝ} (_hab : a ≤ b)
    (hbc : b ≤ c) (_hcd : c ≤ d) :
    (b - a) + (d - c) ≤ (c - a) + (d - b) ∧
    (b - a) + (d - c) ≤ (d - a) + (c - b) := by
  constructor <;> linarith

/-- The cheapest of the three pairings of four points costs at
most a third of the sum of all six pairwise distances. -/
theorem exists_pairing_le (a b c d : Pt) :
    dist a b + dist c d ≤
      (dist a b + dist a c + dist a d + dist b c + dist b d +
        dist c d) / 3 ∨
    dist a c + dist b d ≤
      (dist a b + dist a c + dist a d + dist b c + dist b d +
        dist c d) / 3 ∨
    dist a d + dist b c ≤
      (dist a b + dist a c + dist a d + dist b c + dist b d +
        dist c d) / 3 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have hcd : dist c d = dist d c := dist_comm c d
  linarith

/-- Cost zero forces every partner to sit at the same point. -/
theorem eq_of_cost_eq_zero (p : Fin n → Pt) (σ : Fin n → Fin n)
    (h : cost p σ = 0) (i : Fin n) : p i = p (σ i) := by
  unfold cost at h
  have hsum : (∑ i, dist (p i) (p (σ i))) = 0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => dist_nonneg (x := p j) (y := p (σ j)))).mp
    hsum i (Finset.mem_univ i)
  exact dist_eq_zero.mp hi

/-- Stability: moving every point by at most `ε` moves the cost
of a fixed matching by at most `n * ε`. -/
theorem abs_cost_sub_le (p q : Fin n → Pt) (σ : Fin n → Fin n)
    (ε : ℝ) (h : ∀ i, dist (p i) (q i) ≤ ε) :
    |cost p σ - cost q σ| ≤ n * ε := by
  unfold cost
  have hterm : ∀ i : Fin n,
      |dist (p i) (p (σ i)) - dist (q i) (q (σ i))| ≤ 2 * ε := by
    intro i
    have h1 : dist (p i) (p (σ i)) ≤
        dist (q i) (q (σ i)) + 2 * ε := by
      calc dist (p i) (p (σ i))
          ≤ dist (p i) (q i) + dist (q i) (q (σ i)) +
              dist (q (σ i)) (p (σ i)) := by
            have := dist_triangle (p i) (q i) (p (σ i))
            have := dist_triangle (q i) (q (σ i)) (p (σ i))
            linarith
        _ ≤ dist (q i) (q (σ i)) + 2 * ε := by
            have h2 := h i
            have h3 := h (σ i)
            rw [dist_comm (q (σ i)) (p (σ i))]
            linarith
    have h4 : dist (q i) (q (σ i)) ≤
        dist (p i) (p (σ i)) + 2 * ε := by
      calc dist (q i) (q (σ i))
          ≤ dist (q i) (p i) + dist (p i) (p (σ i)) +
              dist (p (σ i)) (q (σ i)) := by
            have := dist_triangle (q i) (p i) (q (σ i))
            have := dist_triangle (p i) (p (σ i)) (q (σ i))
            linarith
        _ ≤ dist (p i) (p (σ i)) + 2 * ε := by
            have h2 := h i
            have h3 := h (σ i)
            rw [dist_comm (q i) (p i)]
            linarith
    rw [abs_le]
    constructor <;> linarith
  have hsum : |(∑ i, dist (p i) (p (σ i))) -
        (∑ i, dist (q i) (q (σ i)))| ≤ ∑ _i : Fin n, (2 * ε) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => hterm i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have : |(∑ i, dist (p i) (p (σ i))) / 2 -
        (∑ i, dist (q i) (q (σ i))) / 2| =
      |(∑ i, dist (p i) (p (σ i))) -
        (∑ i, dist (q i) (q (σ i)))| / 2 := by
    rw [← sub_div, abs_div]
    norm_num
  rw [this]
  linarith [abs_nonneg ((∑ i, dist (p i) (p (σ i))) -
    (∑ i, dist (q i) (q (σ i))))]

/-- Scale arithmetic: `n ≤ 2 ^ n`, so a near-linear bound is
far below the trivial exponential subset-DP scale; and
`n ^ 2 ≤ n ^ 3` for `n ≥ 1`, the `n ^ (3/2)`-versus-`n` window
in squared form. -/
theorem scale_window (n : ℕ) :
    n ≤ 2 ^ n ∧ (1 ≤ n → n ^ 2 ≤ n ^ 3) := by
  constructor
  · exact Nat.lt_two_pow_self.le
  · intro hn
    have : n ^ 2 * 1 ≤ n ^ 2 * n :=
      Nat.mul_le_mul_left _ hn
    calc n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ n ^ 2 * n := this
      _ = n ^ 3 := by ring

theorem main_subcase (p : Fin n → Pt)
    (h : ∃ σ : Fin n → Fin n, IsMatching σ) :
    (∃ σ : Fin n → Fin n, IsMatching σ ∧
      ∀ τ, IsMatching τ → cost p σ ≤ cost p τ) ∧
    ∀ σ v, cost (fun i => p i + v) σ = cost p σ :=
  ⟨exists_optimal p h, fun σ v => cost_translate p σ v⟩

#print axioms cost_nonneg
#print axioms exists_optimal
#print axioms sum_nn_le_cost
#print axioms cost_le_card_mul
#print axioms cost_translate
#print axioms cost_smul
#print axioms uncross_le
#print axioms line_adjacent_le
#print axioms exists_pairing_le
#print axioms eq_of_cost_eq_zero
#print axioms abs_cost_sub_le
#print axioms scale_window
#print axioms main_subcase

end PlanarMatchingSubcases
