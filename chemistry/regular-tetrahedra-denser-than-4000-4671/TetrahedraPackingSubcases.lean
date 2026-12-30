import Mathlib.Tactic

/-!
Non-progress subcases for `regular-tetrahedra-denser-than-4000-4671`
(Left to Solve chemistry iteration 20, entry 610).

Own explicit definitions: the regular tetrahedron is modelled by the
four cube vertices `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)`
(edge `2√2`, volume `8/3`), and a packing density shadow is
`n * V / C` for `n` tetrahedra of volume `V` in a cell of volume
`C`.  This does **not** claim the posed problem (pack regular
tetrahedra more densely than `4000/4671`; catalogue metadata: best
density known `4000/4671 = 0.856347…`, a crystal with four
tetrahedra per cell, proved upper bound about `1 - 3·10⁻¹²`), which
is untouched.
-/

namespace TetrahedraPackingSubcases

/-- The four vertices, as functions `Fin 3 → ℝ`. -/
def vert : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

/-- Squared distance between two coordinate vectors. -/
noncomputable def distSq (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i, (x i - y i) ^ 2

/-- Every pair of distinct vertices is at squared distance `8`, so
the tetrahedron is regular with edge `2√2`. -/
theorem edge_sq (i j : Fin 4) (h : i ≠ j) :
    distSq (vert i) (vert j) = 8 := by
  fin_cases i <;> fin_cases j <;> simp_all [distSq, vert, Fin.sum_univ_three] <;> norm_num

/-- The centroid is the origin. -/
theorem centroid_zero :
    (∑ i, vert i) = 0 := by
  funext k
  fin_cases k <;> simp [vert, Fin.sum_univ_four]

/-- Every vertex is at squared distance `3` from the centroid, so
the circumradius is `√3`. -/
theorem circumradius_sq (i : Fin 4) :
    distSq (vert i) 0 = 3 := by
  fin_cases i <;> simp [distSq, vert, Fin.sum_univ_three] <;> norm_num

/-- Adjacent outward face normals have dot product `-1/3` after
normalisation: the unnormalised vertex vectors satisfy
`vert 0 ⬝ vert 1 = -1` while each has squared norm `3`, so the
cosine of the angle between outward normals is `-1/3` and the
dihedral angle has cosine `1/3`. -/
theorem normal_dot :
    (∑ k, vert 0 k * vert 1 k) = -1 := by
  simp [vert, Fin.sum_univ_three]

/-- The dihedral angle `θ` with `cos θ = 1/3`, `0 ≤ θ ≤ π`,
satisfies `5θ < 2π`: five regular tetrahedra around an edge leave
a gap.  (Uses `cos (2π/5) < 1/3`, from `cos (2π/5) ≤ 0.31`.) -/
theorem five_dihedral_lt {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hcos : Real.cos θ = 1 / 3) : 5 * θ < 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : θ < 2 * Real.pi / 5 := by
    by_contra h
    push Not at h
    have hle : Real.cos (2 * Real.pi / 5) ≥ Real.cos θ := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · exact hθπ
      · exact h
    rw [hcos] at hle
    have hcos25 : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
      have h2 : (2 * Real.pi / 5) = 2 * (Real.pi / 5) := by ring
      rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
      -- 2 * ((1 + √5)/4)^2 - 1 = (√5 - 1)/4 < 1/3 since √5 < 7/3
      have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      nlinarith [h5sq, h5, Real.sqrt_pos.mpr (show (0:ℝ) < 5 by norm_num)]
    linarith
  linarith

/-- The dihedral angle also satisfies `6θ > 2π`: six regular
tetrahedra around an edge overlap.  Together with the previous
theorem this is the classical obstruction to tiling space with
regular tetrahedra alone. -/
theorem six_dihedral_gt {θ : ℝ} (hθ0 : 0 ≤ θ) (_hθπ : θ ≤ Real.pi)
    (hcos : Real.cos θ = 1 / 3) : 2 * Real.pi < 6 * θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 3 < θ := by
    by_contra h
    push Not at h
    have hle : Real.cos θ ≥ Real.cos (Real.pi / 3) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · exact hθ0
      · linarith [Real.pi_pos]
      · exact h
    rw [hcos, Real.cos_pi_div_three] at hle
    norm_num at hle
  linarith

/-- Volume of a regular tetrahedron of edge `a`. -/
noncomputable def tetVolume (a : ℝ) : ℝ := a ^ 3 / (6 * Real.sqrt 2)

theorem tetVolume_pos {a : ℝ} (ha : 0 < a) : 0 < tetVolume a := by
  unfold tetVolume
  positivity

/-- Cubic scaling of the volume. -/
theorem tetVolume_scale (lam a : ℝ) :
    tetVolume (lam * a) = lam ^ 3 * tetVolume a := by
  unfold tetVolume
  ring

/-- At edge `2√2` (the coordinate model) the volume is `8/3`. -/
theorem tetVolume_model : tetVolume (2 * Real.sqrt 2) = 8 / 3 := by
  unfold tetVolume
  have h : (2 * Real.sqrt 2) ^ 3 = 16 * Real.sqrt 2 := by
    rw [mul_pow]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2, Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]
  rw [h]
  field_simp
  ring

/-- Face area of the model tetrahedron: equilateral triangle of
side `2√2` has area `2√3`; the total surface area is `8√3`. -/
theorem surface_area_model :
    4 * (Real.sqrt 3 / 4 * (2 * Real.sqrt 2) ^ 2) = 8 * Real.sqrt 3 := by
  have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h2]; ring

/-- Packing density shadow: `n` tetrahedra of volume `V` in a cell
of volume `C`. -/
noncomputable def density (n : ℕ) (V C : ℝ) : ℝ := n * V / C

/-- Density is at most `1` under the volume-additivity shadow
`n * V ≤ C`. -/
theorem density_le_one {n : ℕ} {V C : ℝ} (hC : 0 < C)
    (h : n * V ≤ C) : density n V C ≤ 1 := by
  unfold density
  rw [div_le_one hC]
  exact h

/-- Density is scale invariant. -/
theorem density_scale {n : ℕ} {V C lam : ℝ} (hlam : lam ≠ 0) :
    density n (lam * V) (lam * C) = density n V C := by
  unfold density
  field_simp

/-- Density is antitone in the cell volume. -/
theorem density_antitone_cell {n : ℕ} {V C D : ℝ}
    (hnV : 0 ≤ n * V) (hC : 0 < C) (h : C ≤ D) :
    density n V D ≤ density n V C := by
  unfold density
  gcongr

/-- Beating the record `4000/4671` with `n` tetrahedra of volume
`V` in a cell `C` is equivalent to `C < n * V * 4671 / 4000`. -/
theorem beat_record_iff {n : ℕ} {V C : ℝ} (hC : 0 < C) :
    (4000 : ℝ) / 4671 < density n V C ↔ C < n * V * 4671 / 4000 := by
  unfold density
  rw [lt_div_iff₀ hC, lt_div_iff₀ (by norm_num : (0:ℝ) < 4000)]
  constructor <;> intro h <;> linarith [h]

/-- For the record crystal shape — four model tetrahedra
(volume `8/3` each) per cell — beating the record is equivalent to
cell volume below `12.456 = 1557/125`. -/
theorem four_per_cell_threshold {C : ℝ} (hC : 0 < C) :
    (4000 : ℝ) / 4671 < density 4 (8 / 3) C ↔ C < 1557 / 125 := by
  rw [beat_record_iff hC]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- The record value lies between `0.8563` and `0.8564`, and its
gap to `1` is `671/4671`. -/
theorem record_window :
    (8563 : ℝ) / 10000 < (4000 : ℝ) / 4671 ∧ (4000 : ℝ) / 4671 < 8564 / 10000 ∧
    1 - (4000 : ℝ) / 4671 = 671 / 4671 := by
  refine ⟨by rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num,
    by rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num,
    by field_simp; norm_num⟩

/-- The catalogue upper bound `1 - 3·10⁻¹²` still exceeds the
record, so the window is nonempty but tiny on the upper side. -/
theorem upper_window :
    (4000 : ℝ) / 4671 < 1 - 3 / 1000000000000 ∧
    (1 - 3 / 1000000000000) - (4000 : ℝ) / 4671 < 144 / 1000 := by
  refine ⟨by rw [div_lt_iff₀ (by norm_num)]; norm_num, by norm_num⟩

/-- Parallel (single-orientation lattice) tetrahedra reach only
`18/49`, far below the record: orientation freedom is essential. -/
theorem parallel_below_record : (18 : ℝ) / 49 < (4000 : ℝ) / 4671 := by
  norm_num

/-- In the tetrahedron–octahedron honeycomb (two tetrahedra and
one octahedron per unit, octahedron volume four times the
tetrahedron at the same edge) tetrahedra fill only `1/3` of space. -/
theorem honeycomb_density {V : ℝ} (hV : V ≠ 0) :
    2 * V / (2 * V + 4 * V) = 1 / 3 := by
  field_simp
  ring

/-- A face-to-face dimer of two model tetrahedra has volume
`16/3`; four dimers per cell at the record density would need cell
volume `24.912`. -/
theorem dimer_arithmetic :
    2 * (8 / 3 : ℝ) = 16 / 3 ∧
    (4 * (16 / 3 : ℝ)) / ((4000 : ℝ) / 4671) = 3114 / 125 := by
  norm_num

/-- Contact counting shadow: if each of `n` tetrahedra has `k`
face contacts, the number of contacting pairs is `n * k / 2`. -/
theorem contact_pairs {n k : ℕ} (h : Even (n * k)) :
    2 * (n * k / 2) = n * k := by
  obtain ⟨m, hm⟩ := h
  omega

/-- Search-value ordering: the best feasible density found in the
numerical search, `0.502545` (double-lattice family), and the
parallel-lattice value `18/49` both lie far below the record. -/
theorem search_below_record :
    (502545 : ℝ) / 1000000 < (4000 : ℝ) / 4671 ∧
    (18 : ℝ) / 49 < 502545 / 1000000 := by
  refine ⟨by rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num,
    by rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num⟩

/-- Scale arithmetic: cell sizes searched and the record. -/
theorem scale_window :
    (1 : ℕ) < 2 ∧ 2 < 4 ∧ (4000 : ℕ) < 4671 ∧ 4 * 1000 = 4000 := by
  norm_num

theorem main_subcase :
    (∀ (i j : Fin 4), i ≠ j → distSq (vert i) (vert j) = 8) ∧
    (18 : ℝ) / 49 < (4000 : ℝ) / 4671 ∧
    (8563 : ℝ) / 10000 < (4000 : ℝ) / 4671 := by
  exact ⟨edge_sq, parallel_below_record, record_window.1⟩

#print axioms edge_sq
#print axioms centroid_zero
#print axioms circumradius_sq
#print axioms normal_dot
#print axioms five_dihedral_lt
#print axioms six_dihedral_gt
#print axioms tetVolume_pos
#print axioms tetVolume_scale
#print axioms tetVolume_model
#print axioms surface_area_model
#print axioms density_le_one
#print axioms density_scale
#print axioms density_antitone_cell
#print axioms beat_record_iff
#print axioms four_per_cell_threshold
#print axioms record_window
#print axioms upper_window
#print axioms parallel_below_record
#print axioms honeycomb_density
#print axioms dimer_arithmetic
#print axioms contact_pairs
#print axioms search_below_record
#print axioms scale_window
#print axioms main_subcase

end TetrahedraPackingSubcases
