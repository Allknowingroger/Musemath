import Mathlib.Tactic

/-!
# Regular 9-simplex: every facet is stable

Iteration 43, Left to Solve physics problem
`monostable-homogeneous-simplex-dimension-nine` (Lean contract).

Honest scope: this file does **not** answer whether a monostable
homogeneous simplex exists in `ℝ^9`, and is explicitly non-progress
against that question.  It proves one exact subcase: for the standard
regular 9-simplex with vertices `e_i` (`i : Fin 10`) in `ℝ^10`, lying
in the hyperplane `∑ x = 1`, the orthogonal projection of the centroid
`G = (1/10, …, 1/10)` onto the affine hull of the facet opposite `e_i`
is the facet centroid `P_i` (coordinate `0` at `i`, `1/9` elsewhere).
`P_i` has strictly positive barycentric coordinates on that facet, so
it lies in the facet's relative interior: every one of the ten facets
is stable, and in particular this simplex is not monostable.

Stability is encoded here directly: a facet opposite `i` is stable if
some point `P` with strictly positive barycentric coordinates on the
facet (coefficients summing to `1`, positive at every `j ≠ i`, zero at
`i`) is a closest point of the facet's affine hull
`{x | x i = 0 ∧ ∑ k, x k = 1}` to the centroid `G`, closeness measured
by the squared Euclidean distance `dot (G - x) (G - x)`.
-/

namespace MonostableSimplex43

open Finset

/-- Points of `ℝ^10`. -/
abbrev Pt := Fin 10 → ℝ

/-- The `i`-th vertex `e_i` of the standard simplex. -/
def vertex (i : Fin 10) : Pt := fun k => if k = i then 1 else 0

/-- Centroid of the ten vertices. -/
noncomputable def centroid : Pt := fun _ => 1 / 10

/-- Centroid of the facet opposite `e_i`. -/
noncomputable def facetCentroid (i : Fin 10) : Pt := fun k => if k = i then 0 else 1 / 9

/-- Euclidean dot product on `ℝ^10`. -/
def dot (u v : Pt) : ℝ := ∑ k, u k * v k

/-- Barycentric coefficients of the facet centroid on its facet. -/
noncomputable def facetCoeff (i j : Fin 10) : ℝ := if j = i then 0 else 1 / 9

/-- A facet opposite `i` is stable: some point with strictly positive
barycentric coordinates on the facet is a closest point of the facet's
affine hull to the centroid. -/
def StableFacet (i : Fin 10) : Prop :=
  ∃ P : Pt, ∃ c : Fin 10 → ℝ,
    P = ∑ j, c j • vertex j ∧
    (∀ j, j ≠ i → 0 < c j) ∧
    c i = 0 ∧
    (∑ j, c j) = 1 ∧
    ∀ x : Pt, x i = 0 → (∑ k, x k) = 1 →
      dot (centroid - P) (centroid - P) ≤ dot (centroid - x) (centroid - x)

theorem dot_vertex (u : Pt) (j : Fin 10) : dot u (vertex j) = u j := by
  unfold dot vertex
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem dot_const (u : Pt) (a : ℝ) :
    dot u (fun _ => a) = a * ∑ k, u k := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dot_add_right (u v w : Pt) :
    dot u (v + w) = dot u v + dot u w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    simp [Pi.add_apply]; ring

theorem dot_smul_right (u v : Pt) (a : ℝ) :
    dot u (a • v) = a * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    simp [Pi.smul_apply]; ring

theorem dot_self_nonneg (u : Pt) : 0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

theorem centroid_eq_average :
    centroid = (1 / 10 : ℝ) • ∑ i, vertex i := by
  funext k
  simp [centroid, vertex, Finset.sum_apply, Finset.mem_univ]

theorem facetCentroid_eq_barycentric (i : Fin 10) :
    facetCentroid i = ∑ j, facetCoeff i j • vertex j := by
  funext k
  rw [Finset.sum_apply]
  by_cases hk : k = i
  · subst hk
    rw [show facetCentroid k k = 0 from by simp [facetCentroid]]
    symm
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = k
    · subst hc; simp [facetCoeff]
    · simp [vertex, Ne.symm hc]
  · have h : (∑ j, (facetCoeff i j • vertex j) k) = facetCoeff i k := by
      rw [Finset.sum_eq_single k]
      · simp [vertex]
      · intro j _ hj
        simp [vertex, Ne.symm hj]
      · simp
    rw [h]
    simp [facetCentroid, facetCoeff, hk]

theorem facetCoeff_pos {i j : Fin 10} (hj : j ≠ i) :
    0 < facetCoeff i j := by
  simp [facetCoeff, hj]

theorem facetCoeff_self (i : Fin 10) : facetCoeff i i = 0 := by
  simp [facetCoeff]

theorem facetCoeff_sum (i : Fin 10) : (∑ j, facetCoeff i j) = 1 := by
  have h : (∑ j, facetCoeff i j)
      = ∑ j ∈ Finset.univ.erase i, (1 / 9 : ℝ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), facetCoeff_self,
      add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      simp [facetCoeff, (Finset.mem_erase.mp hj).1]
  rw [h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem sum_facetCentroid (i : Fin 10) :
    (∑ k, facetCentroid i k) = 1 := by
  have h : (∑ k, facetCentroid i k)
      = ∑ k ∈ Finset.univ.erase i, (1 / 9 : ℝ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      show facetCentroid i i = 0 from by simp [facetCentroid], add_zero]
    exact Finset.sum_congr rfl fun k hk => by
      simp [facetCentroid, (Finset.mem_erase.mp hk).1]
  rw [h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem dot_comm (u v : Pt) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem dot_add_left (u v w : Pt) :
    dot (u + v) w = dot u w + dot v w := by
  rw [dot_comm (u + v) w, dot_add_right, dot_comm w u, dot_comm w v]

theorem dot_smul_left (u v : Pt) (a : ℝ) :
    dot (a • u) v = a * dot u v := by
  rw [dot_comm (a • u) v, dot_smul_right, dot_comm v u]

theorem dot_sub_right (u v w : Pt) :
    dot u (v - w) = dot u v - dot u w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    simp [Pi.sub_apply]; ring

theorem dot_sub_left (u v w : Pt) :
    dot (u - v) w = dot u w - dot v w := by
  rw [dot_comm (u - v) w, dot_sub_right, dot_comm w u, dot_comm w v]

/-- The displacement from facet centroid to centroid, decomposed into a
constant vector plus a multiple of `e_i`. -/
theorem centroid_sub_facetCentroid (i : Fin 10) :
    centroid - facetCentroid i
      = (-1 / 90 : ℝ) • (fun _ => (1 : ℝ)) + (1 / 9 : ℝ) • vertex i := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [centroid, facetCentroid, vertex]
    norm_num
  · simp [centroid, facetCentroid, vertex, hk]
    norm_num

/-- Orthogonality: `centroid - P_i` is orthogonal to every displacement
within the facet's affine hull. -/
theorem orthogonal_facet (i : Fin 10) (x : Pt)
    (hxi : x i = 0) (hxsum : (∑ k, x k) = 1) :
    dot (centroid - facetCentroid i) (facetCentroid i - x) = 0 := by
  rw [centroid_sub_facetCentroid, dot_add_left, dot_smul_left,
    dot_smul_left]
  have hsum : (∑ k, (facetCentroid i - x) k) = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, sum_facetCentroid, hxsum]
  have hi : (facetCentroid i - x) i = 0 := by
    simp [Pi.sub_apply, facetCentroid, hxi]
  have hconst : dot (fun _ => (1 : ℝ)) (facetCentroid i - x) = 0 := by
    rw [dot_comm, dot_const, hsum]
    ring
  have hvertex : dot (vertex i) (facetCentroid i - x) = 0 := by
    rw [dot_comm, dot_vertex, hi]
  rw [hconst, hvertex]
  ring

/-- Pythagoras: the facet centroid is the closest point of the facet's
affine hull to the centroid. -/
theorem facetCentroid_closest (i : Fin 10) (x : Pt)
    (hxi : x i = 0) (hxsum : (∑ k, x k) = 1) :
    dot (centroid - facetCentroid i) (centroid - facetCentroid i)
      ≤ dot (centroid - x) (centroid - x) := by
  have hdecomp : centroid - x
      = (centroid - facetCentroid i) + (facetCentroid i - x) := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hexpand :
      dot (centroid - x) (centroid - x)
        = dot (centroid - facetCentroid i) (centroid - facetCentroid i)
          + dot (facetCentroid i - x) (facetCentroid i - x) := by
    rw [hdecomp, dot_add_left, dot_add_right, dot_add_right,
      orthogonal_facet i x hxi hxsum,
      dot_comm (facetCentroid i - x) (centroid - facetCentroid i),
      orthogonal_facet i x hxi hxsum]
    ring
  rw [hexpand]
  have := dot_self_nonneg (facetCentroid i - x)
  linarith

/-- Every facet of the standard regular 9-simplex is stable. -/
theorem stableFacet_all (i : Fin 10) : StableFacet i := by
  refine ⟨facetCentroid i, facetCoeff i,
    facetCentroid_eq_barycentric i, fun j hj => facetCoeff_pos hj,
    facetCoeff_self i, facetCoeff_sum i, fun x hxi hxsum =>
      facetCentroid_closest i x hxi hxsum⟩

noncomputable instance : DecidablePred StableFacet := fun _ => Classical.propDecidable _

/-- All ten facets are stable. -/
theorem stableFacet_card :
    (Finset.univ.filter StableFacet).card = 10 := by
  rw [Finset.filter_true_of_mem (fun i _ => stableFacet_all i)]
  simp

/-- In particular the regular simplex is not monostable: it does not
have exactly one stable facet. -/
theorem not_monostable :
    ¬ (Finset.univ.filter StableFacet).card = 1 := by
  rw [stableFacet_card]
  norm_num

/-- The simplex is regular: distinct vertices are at squared distance
`2` from each other. -/
theorem vertex_dist_sq {i j : Fin 10} (hij : i ≠ j) :
    dot (vertex i - vertex j) (vertex i - vertex j) = 2 := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  have hii : dot (vertex i) (vertex i) = 1 := by
    rw [dot_vertex]; simp [vertex]
  have hjj : dot (vertex j) (vertex j) = 1 := by
    rw [dot_vertex]; simp [vertex]
  have hij' : dot (vertex i) (vertex j) = 0 := by
    rw [dot_vertex]; simp [vertex, Ne.symm hij]
  have hji : dot (vertex j) (vertex i) = 0 := by
    rw [dot_vertex]; simp [vertex, hij]
  rw [hii, hjj, hij', hji]
  norm_num

#print axioms stableFacet_all
#print axioms stableFacet_card
#print axioms not_monostable
#print axioms vertex_dist_sq
#print axioms centroid_eq_average

end MonostableSimplex43
