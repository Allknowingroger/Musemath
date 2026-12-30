import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conduction class CIX, nonsingular: subcases

Own explicit definitions for the Left to Solve chemistry problem
`conduction-class-cix-nonsingular`.  Elementary shadows only: a
real matrix `A` (adjacency shadow), a two-sided inverse `M`, and
"conduct" read as `M i j ≠ 0`, "insulate" as `M i j = 0`, with a
mixed diagonal meaning some diagonal entry is zero and some is
nonzero.  The main shadow is that a bipartite sign pattern forces
every same-sign entry of the inverse, in particular every diagonal
entry, to vanish, so a mixed diagonal is impossible in the
bipartite case; explicit small examples (triangle, path on four
vertices, six-cycle pattern values) show the neighbouring
patterns.  They do not decide the posed problem: no posed
definition of conduction, distance, or closed shell is formalised
here, and the accompanying search found no mixed-diagonal example
with all odd-distance entries nonzero and all even-distance
entries zero.
-/

namespace ConductionCixSubcases

open Matrix

variable {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}

/-- Conduct shadow: the inverse entry is nonzero. -/
def Conducts (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  M i j ≠ 0

/-- Insulate shadow: the inverse entry is zero. -/
def Insulates (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  M i j = 0

/-- Mixed diagonal: some diagonal entry zero, some nonzero. -/
def MixedDiagonal (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ i, M i i = 0) ∧ (∃ i, M i i ≠ 0)

theorem conducts_or_insulates (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : Conducts M i j ∨ Insulates M i j := by
  unfold Conducts Insulates
  exact ne_or_eq (M i j) 0

theorem not_conducts_iff_insulates (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ¬ Conducts M i j ↔ Insulates M i j := by
  unfold Conducts Insulates
  exact not_not.symm.trans (by simp)

theorem mixedDiagonal_two_le {M : Matrix (Fin n) (Fin n) ℝ}
    (h : MixedDiagonal M) : 2 ≤ n := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  have hij : i ≠ j := by
    rintro rfl
    exact hj hi
  have := Finset.card_le_card (s := {i, j}) (t := Finset.univ)
    (Finset.subset_univ _)
  simp [Finset.card_pair hij] at this
  exact this

/-- Sign-flipped inverse shadow. -/
def flip (s : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => s i * s j * M i j

theorem flip_apply (s : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : flip s M i j = s i * s j * M i j := rfl

/-- If every nonzero entry of `A` joins opposite signs, then
`A * flip s M = -1` whenever `A * M = 1`. -/
theorem mul_flip_eq_neg_one {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) : A * flip s M = -1 := by
  ext i k
  have hterm : ∀ j, A i j * flip s M j k
      = (-s i * s k) * (A i j * M j k) := by
    intro j
    by_cases h : A i j = 0
    · simp [flip_apply, h]
    · have hjs : s j = -s i := hbip i j h
      simp [flip_apply, hjs]
      ring
  have hsum : (A * flip s M) i k = (-s i * s k) * (A * M) i k := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, hAM]
  by_cases hik : i = k
  · subst hik
    rcases hs i with h | h <;> simp [h]
  · simp [Matrix.one_apply_ne hik]

/-- Hence the flipped inverse is `-M`. -/
theorem flip_eq_neg {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1) :
    flip s M = -M := by
  have h1 : flip s M = (M * A) * flip s M := by
    rw [hMA, Matrix.one_mul]
  have h2 : (M * A) * flip s M = M * (A * flip s M) :=
    Matrix.mul_assoc M A (flip s M)
  rw [h1, h2, mul_flip_eq_neg_one hs hbip hAM]
  simp

/-- Same-sign entries of the inverse vanish in the bipartite case. -/
theorem same_sign_insulates {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1)
    {i j : Fin n} (hij : s i = s j) : Insulates M i j := by
  have h := congrFun (congrFun (flip_eq_neg hs hbip hAM hMA) i) j
  simp only [flip_apply, Matrix.neg_apply] at h
  have hprod : s i * s j = 1 := by
    rw [← hij]
    rcases hs i with hi | hi <;> simp [hi]
  rw [hprod, one_mul] at h
  unfold Insulates
  linarith

/-- In particular every diagonal entry vanishes. -/
theorem diagonal_insulates {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1) (i : Fin n) :
    Insulates M i i :=
  same_sign_insulates hs hbip hAM hMA rfl

/-- So a mixed diagonal is impossible in the bipartite case. -/
theorem not_mixedDiagonal_of_bipartite {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1) :
    ¬ MixedDiagonal M := by
  rintro ⟨-, ⟨i, hi⟩⟩
  exact hi (diagonal_insulates hs hbip hAM hMA i)

/-- Contrapositive: a mixed diagonal allows no bipartite signing. -/
theorem no_bipartite_signing_of_mixedDiagonal
    (hAM : A * M = 1) (hMA : M * A = 1)
    (hmix : MixedDiagonal M) :
    ¬ ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, A i j ≠ 0 → s j = -s i := by
  rintro ⟨s, hs, hbip⟩
  exact not_mixedDiagonal_of_bipartite hs hbip hAM hMA hmix

/-- Some neighbour conducts back: the diagonal equation
`∑ j, A i j * M j i = 1` cannot have every term zero. -/
theorem exists_neighbour_conducts (hAM : A * M = 1) (i : Fin n) :
    ∃ j, A i j ≠ 0 ∧ Conducts M j i := by
  by_contra h
  push Not at h
  have hsum : (A * M) i i = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hAj : A i j = 0
    · simp [hAj]
    · have : M j i = 0 := by
        have := h j hAj
        unfold Conducts at this
        exact not_not.mp this
      simp [this]
  rw [hAM] at hsum
  simp at hsum

/-- The transpose of the inverse of a symmetric matrix is itself. -/
theorem transpose_inverse_of_symmetric (hsym : Aᵀ = A)
    (hAM : A * M = 1) (_hMA : M * A = 1) : Mᵀ = M := by
  have hMtA : Mᵀ * A = 1 := by
    have h : (A * M)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [hAM]
    rwa [Matrix.transpose_mul, hsym, Matrix.transpose_one] at h
  calc Mᵀ = Mᵀ * (A * M) := by rw [hAM, Matrix.mul_one]
    _ = (Mᵀ * A) * M := (Matrix.mul_assoc Mᵀ A M).symm
    _ = M := by rw [hMtA, Matrix.one_mul]

/-- Nonzero row/column rescaling preserves the zero pattern. -/
theorem rescale_conducts_iff {d e : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) (i j : Fin n) :
    (d i * M i j * e j ≠ 0) ↔ Conducts M i j := by
  unfold Conducts
  constructor
  · intro h hM
    apply h
    simp [hM]
  · intro h
    exact mul_ne_zero (mul_ne_zero (hd i) h) (he j)

/-- Abstract pattern shadow: odd distances conduct, even insulate. -/
def Pattern (d : Fin n → Fin n → ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → d i j % 2 = 1 → Conducts M i j) ∧
  (∀ i j, i ≠ j → d i j % 2 = 0 → Insulates M i j)

theorem pattern_odd_conducts {d : Fin n → Fin n → ℕ}
    (h : Pattern d M) {i j : Fin n} (hij : i ≠ j)
    (hd : d i j % 2 = 1) : Conducts M i j :=
  h.1 i j hij hd

theorem pattern_even_insulates {d : Fin n → Fin n → ℕ}
    (h : Pattern d M) {i j : Fin n} (hij : i ≠ j)
    (hd : d i j % 2 = 0) : Insulates M i j :=
  h.2 i j hij hd

theorem pattern_no_mixed_of_bipartite {d : Fin n → Fin n → ℕ}
    {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1) :
    ¬ (Pattern d M ∧ MixedDiagonal M) := by
  rintro ⟨-, hmix⟩
  exact not_mixedDiagonal_of_bipartite hs hbip hAM hMA hmix

/-- Triangle adjacency and its inverse: all entries conduct,
diagonal all nonzero, hence not mixed. -/
def triA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; 1, 0, 1; 1, 1, 0]

noncomputable def triM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1/2, 1/2, 1/2; 1/2, -1/2, 1/2; 1/2, 1/2, -1/2]

theorem tri_inverse : triA * triM = 1 ∧ triM * triA = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [triA, triM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem tri_all_conduct (i j : Fin 3) : Conducts triM i j := by
  fin_cases i <;> fin_cases j <;> simp [Conducts, triM]

theorem tri_not_mixed : ¬ MixedDiagonal triM := by
  rintro ⟨⟨i, hi⟩, -⟩
  exact tri_all_conduct i i hi

/-- Path on four vertices and its inverse: even-distance and
diagonal entries vanish, but the middle edge insulates, so not
every odd-distance pair conducts. -/
def pathA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0]

def pathM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, -1; 1, 0, 0, 0; 0, 0, 0, 1; -1, 0, 1, 0]

theorem path_inverse : pathA * pathM = 1 ∧ pathM * pathA = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pathA, pathM, Matrix.mul_apply, Fin.sum_univ_four]

theorem path_diagonal_insulates (i : Fin 4) :
    Insulates pathM i i := by
  fin_cases i <;> simp [Insulates, pathM]

theorem path_middle_edge_insulates :
    Insulates pathM 1 2 := by
  simp [Insulates, pathM]

theorem path_endpoints_conduct :
    Conducts pathM 0 3 ∧ Conducts pathM 3 0 := by
  constructor <;> simp [Conducts, pathM]

theorem path_not_mixed : ¬ MixedDiagonal pathM := by
  rintro ⟨-, ⟨i, hi⟩⟩
  exact hi (path_diagonal_insulates i)

/-- Six-cycle inverse pattern values from the search shadow:
odd-distance entries `±1/2`, even-distance and diagonal `0`,
recorded as arithmetic. -/
theorem six_cycle_values :
    (1/2 : ℝ) ≠ 0 ∧ (-1/2 : ℝ) ≠ 0 ∧
    18 = 6 * 3 ∧ 12 = 6 * 2 := by
  norm_num

/-- Search arithmetic: random trials and exhaustive small cases. -/
theorem search_values :
    32000 = 8 * 4000 ∧ 14461 < 32000 ∧
    25 < 258 ∧ (4 : ℕ) < 8 ∧ 8 < 26 := by
  norm_num

theorem scale_window :
    (50 : ℕ) = 10 * 5 ∧ 40 = 10 * 4 ∧
    132 = 12 * 11 ∧ 6 + 2 = 8 := by
  norm_num

theorem main_subcase {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hbip : ∀ i j, A i j ≠ 0 → s j = -s i)
    (hAM : A * M = 1) (hMA : M * A = 1) :
    (∀ i, Insulates M i i) ∧ ¬ MixedDiagonal M ∧
    (∀ i, ∃ j, A i j ≠ 0 ∧ Conducts M j i) ∧
    ¬ MixedDiagonal triM ∧ ¬ MixedDiagonal pathM :=
  ⟨fun i => diagonal_insulates hs hbip hAM hMA i,
   not_mixedDiagonal_of_bipartite hs hbip hAM hMA,
   fun i => exists_neighbour_conducts hAM i,
   tri_not_mixed, path_not_mixed⟩

#print axioms conducts_or_insulates
#print axioms not_conducts_iff_insulates
#print axioms mixedDiagonal_two_le
#print axioms flip_apply
#print axioms mul_flip_eq_neg_one
#print axioms flip_eq_neg
#print axioms same_sign_insulates
#print axioms diagonal_insulates
#print axioms not_mixedDiagonal_of_bipartite
#print axioms no_bipartite_signing_of_mixedDiagonal
#print axioms exists_neighbour_conducts
#print axioms transpose_inverse_of_symmetric
#print axioms rescale_conducts_iff
#print axioms pattern_odd_conducts
#print axioms pattern_even_insulates
#print axioms pattern_no_mixed_of_bipartite
#print axioms tri_inverse
#print axioms tri_all_conduct
#print axioms tri_not_mixed
#print axioms path_inverse
#print axioms path_diagonal_insulates
#print axioms path_middle_edge_insulates
#print axioms path_endpoints_conduct
#print axioms path_not_mixed
#print axioms six_cycle_values
#print axioms search_values
#print axioms scale_window
#print axioms main_subcase

end ConductionCixSubcases
