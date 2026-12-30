import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# e-bip-euclid-subq — non-progress subcases (entry 554)

Own explicit definitions.  The posed question — exact Euclidean
bipartite matching in the plane in truly subquadratic time,
catalogue known `Õ(n²)` exact, `Õ(n^{1.5} log Δ)` for integer
coordinates (many-to-many), near-linear `(1+ε)`-approximation —
is untouched; no subquadratic algorithm and no lower bound is
given here.

Proved shadows: a matching is a bijection between the two point
sets and its cost is the sum of matched distances; the cost is
nonnegative, an optimal matching exists, and the optimum is at
most the cost of every matching; nearest-neighbour distances sum
to a lower bound and a diameter bounds the cost above; swapping
two partners does not increase the cost exactly when the crossed
pairing is no more expensive (the uncrossing/exchange shadow);
translating both point sets, or scaling them, preserves or
scales every matching cost, so the optimum is translation
invariant and homogeneous; if the two point sets agree pointwise
the identity matching has cost zero and is optimal; there are
`n !` matchings and `n * n` candidate pairs, while keeping `k`
candidates per left point leaves at most `n * k` candidate
edges; the subquadratic scale arithmetic `n ^ 3 < (n ^ 2) ^ 2`
for `n ≥ 2` (the square of `n ^ (3/2)` against `n ^ 2`).
-/

namespace BipEuclidSubcases

open Finset

variable {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]

/-- Cost of the matching `σ` between left points `A` and right
points `B`. -/
def cost (A B : Fin n → E) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, dist (A i) (B (σ i))

theorem cost_nonneg (A B : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    0 ≤ cost A B σ :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

/-- An optimal matching exists. -/
theorem exists_optimal (A B : Fin n → E) :
    ∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
      cost A B σ ≤ cost A B τ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_min_image Finset.univ (cost A B)
      ⟨1, Finset.mem_univ 1⟩
  exact ⟨σ, fun τ => hσ τ (Finset.mem_univ τ)⟩

/-- Nearest-neighbour lower bound: if `m i` lower-bounds every
distance from `A i`, the `m i` sum to a lower bound. -/
theorem sum_le_cost_of_forall_le (A B : Fin n → E) (m : Fin n → ℝ)
    (hm : ∀ i j, m i ≤ dist (A i) (B j)) (σ : Equiv.Perm (Fin n)) :
    ∑ i, m i ≤ cost A B σ :=
  Finset.sum_le_sum fun i _ => hm i (σ i)

/-- Diameter upper bound. -/
theorem cost_le_card_mul (A B : Fin n → E) (D : ℝ)
    (hD : ∀ i j, dist (A i) (B j) ≤ D) (σ : Equiv.Perm (Fin n)) :
    cost A B σ ≤ n * D := by
  calc cost A B σ ≤ ∑ _i : Fin n, D :=
        Finset.sum_le_sum fun i _ => hD i (σ i)
    _ = n * D := by simp

/-- Exchange criterion: swapping the partners of `i` and `j`
does not increase the cost when the swapped pairing is no more
expensive.  This is the local-optimality/uncrossing shadow; in
the plane a crossing pair always admits such a swap, which is
not proved here. -/
theorem cost_swap_le (A B : Fin n → E) (σ : Equiv.Perm (Fin n))
    {i j : Fin n}
    (h : dist (A i) (B (σ j)) + dist (A j) (B (σ i)) ≤
      dist (A i) (B (σ i)) + dist (A j) (B (σ j))) :
    cost A B (σ * Equiv.swap i j) ≤ cost A B σ := by
  by_cases hij : i = j
  · subst hij
    apply le_of_eq
    unfold cost
    exact Finset.sum_congr rfl fun k _ => by
      simp [Equiv.Perm.mul_apply]
  · have key : ∀ f : Fin n → ℝ,
        ∑ k, f k = (f i + f j) + ∑ k ∈ Finset.univ \ {i, j}, f k := by
      intro f
      rw [← Finset.sum_sdiff (Finset.subset_univ {i, j}),
        Finset.sum_pair hij]
      ring
    have hsdiff : (∑ k ∈ Finset.univ \ {i, j},
          dist (A k) (B ((σ * Equiv.swap i j) k))) =
        ∑ k ∈ Finset.univ \ {i, j}, dist (A k) (B (σ k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hk
      simp [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    unfold cost
    rw [key, key, hsdiff]
    have hi : dist (A i) (B ((σ * Equiv.swap i j) i)) =
        dist (A i) (B (σ j)) := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hj : dist (A j) (B ((σ * Equiv.swap i j) j)) =
        dist (A j) (B (σ i)) := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [hi, hj]
    linarith

/-- Translating both point sets preserves every matching cost. -/
theorem cost_translate (A B : Fin n → E) (t : E)
    (σ : Equiv.Perm (Fin n)) :
    cost (fun i => A i + t) (fun i => B i + t) σ = cost A B σ := by
  unfold cost
  exact Finset.sum_congr rfl fun i _ => dist_add_right _ _ _

/-- Scaling both point sets scales every matching cost. -/
theorem cost_smul {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (A B : Fin n → F) (s : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    cost (fun i => s • A i) (fun i => s • B i) σ =
      |s| * cost A B σ := by
  unfold cost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => dist_smul₀ s _ _

/-- If the point sets agree pointwise, the identity matching
has cost zero. -/
theorem cost_id_eq_zero (A : Fin n → E) : cost A A 1 = 0 := by
  simp [cost]

/-- Hence it is optimal. -/
theorem cost_id_le (A : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    cost A A 1 ≤ cost A A σ := by
  rw [cost_id_eq_zero]; exact cost_nonneg A A σ

/-- There are `n !` matchings. -/
theorem card_matchings : Fintype.card (Equiv.Perm (Fin n)) =
    Nat.factorial n := by
  simp [Fintype.card_perm]

/-- There are `n * n` candidate pairs. -/
theorem card_pairs :
    Fintype.card (Fin n × Fin n) = n * n := by
  simp

/-- Keeping `k` candidates per left point leaves at most
`n * k` candidate edges. -/
theorem card_candidates_le (S : Fin n → Finset (Fin n)) (k : ℕ)
    (hk : ∀ i, (S i).card ≤ k) :
    (∑ i, (S i).card) ≤ n * k := by
  calc (∑ i, (S i).card) ≤ ∑ _i : Fin n, k :=
        Finset.sum_le_sum fun i _ => hk i
    _ = n * k := by simp

/-- Subquadratic scale arithmetic: the square of `n ^ (3/2)`,
namely `n ^ 3`, is below the square of `n ^ 2` for `n ≥ 2`. -/
theorem cube_lt_sq_sq {m : ℕ} (hm : 2 ≤ m) :
    m ^ 3 < (m ^ 2) ^ 2 := by
  have h : m ^ 3 < m ^ 4 :=
    pow_lt_pow_right₀ (by omega) (by norm_num)
  calc m ^ 3 < m ^ 4 := h
    _ = (m ^ 2) ^ 2 := by ring

theorem main_subcase (A B : Fin n → E) :
    (∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
      cost A B σ ≤ cost A B τ) ∧
    (∀ σ : Equiv.Perm (Fin n), 0 ≤ cost A B σ) ∧
    Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n :=
  ⟨exists_optimal A B, cost_nonneg A B, card_matchings⟩

#print axioms cost_nonneg
#print axioms exists_optimal
#print axioms sum_le_cost_of_forall_le
#print axioms cost_le_card_mul
#print axioms cost_swap_le
#print axioms cost_translate
#print axioms cost_smul
#print axioms cost_id_eq_zero
#print axioms cost_id_le
#print axioms card_matchings
#print axioms card_pairs
#print axioms card_candidates_le
#print axioms cube_lt_sq_sq
#print axioms main_subcase

end BipEuclidSubcases
