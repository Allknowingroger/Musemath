import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# A rank-four three-qubit PPT state and its white-noise mixture

Explicitly non-progress subcase of `rank-four-ppt-white-noise`:
whether *every* rank-four three-qubit PPT state becomes fully
separable at white-noise level `λ₀ = 1 - 1/√2` is untouched.

What is proved here is one explicit example.  The state `ρ` diagonal
in the computational basis with weight `1/4` on the four even-parity
basis states `000, 011, 101, 110` (and `0` elsewhere) is positive
semidefinite, Hermitian, of trace one and of rank exactly four; each
of the three partial transposes fixes it, so it is PPT across all
three cuts; it is the uniform average of four computational
product-basis projectors; and its white-noise mixture at `λ₀` is
diagonal with explicit nonnegative weights summing to one, i.e. an
explicit convex combination of the eight computational product-basis
projectors, hence fully separable for this state.
-/

namespace RankFourPPTWhiteNoise

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-- Computational-basis index for three qubits. -/
abbrev Idx := Fin 2 × Fin 2 × Fin 2

/-- Even-parity weight: `1/4` on `000, 011, 101, 110`, else `0`. -/
noncomputable def w (p : Idx) : ℝ :=
  if (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0 then 1 / 4 else 0

/-- The explicit rank-four state. -/
noncomputable def rho : Matrix Idx Idx ℂ := diagonal fun p => (w p : ℂ)

/-- Partial transpose on the first qubit. -/
def pt1 (A : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun p q => A (q.1, p.2) (p.1, q.2)

/-- Partial transpose on the second qubit. -/
def pt2 (A : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun p q => A (p.1, q.2.1, p.2.2) (q.1, p.2.1, q.2.2)

/-- Partial transpose on the third qubit. -/
def pt3 (A : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun p q => A (p.1, p.2.1, q.2.2) (q.1, q.2.1, p.2.2)

theorem w_nonneg (p : Idx) : 0 ≤ w p := by
  unfold w; split <;> norm_num

theorem w_sum : ∑ p, w p = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, w]
  norm_num

theorem rho_posSemidef : rho.PosSemidef := by
  rw [rho, posSemidef_diagonal_iff]
  intro p
  exact_mod_cast w_nonneg p

theorem rho_isHermitian : rho.IsHermitian := rho_posSemidef.isHermitian

theorem rho_trace : rho.trace = 1 := by
  rw [rho, Matrix.trace_diagonal]
  rw [← Complex.ofReal_sum, w_sum]
  norm_num

/-- The state has rank exactly four. -/
theorem rho_rank : rho.rank = 4 := by
  rw [rho, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun p : Idx => (w p : ℂ) ≠ 0)
      = Finset.univ.filter
          (fun p : Idx => (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0) := by
    apply Finset.filter_congr
    intro p _
    unfold w
    split_ifs with hp
    · simp [hp]
    · simp [hp]
  rw [hfilter]
  decide

/-- A diagonal matrix is fixed by each partial transpose. -/
theorem pt1_rho : pt1 rho = rho := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pt1, rho, diagonal_apply]
  by_cases h : (a', b, c) = (a, b', c')
  · have : a = a' ∧ b = b' ∧ c = c' := by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1.symm, h.2.1, h.2.2⟩
    simp [this]
  · have h' : ¬ ((a, b, c) = (a', b', c')) := by
      rintro h2
      apply h
      simp only [Prod.mk.injEq] at h2 ⊢
      exact ⟨h2.1.symm, h2.2.1, h2.2.2⟩
    simp [h, h']

theorem pt2_rho : pt2 rho = rho := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pt2, rho, diagonal_apply]
  by_cases h : (a, b', c) = (a', b, c')
  · have : a = a' ∧ b = b' ∧ c = c' := by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1.symm, h.2.2⟩
    simp [this]
  · have h' : ¬ ((a, b, c) = (a', b', c')) := by
      rintro h2
      apply h
      simp only [Prod.mk.injEq] at h2 ⊢
      exact ⟨h2.1, h2.2.1.symm, h2.2.2⟩
    simp [h, h']

theorem pt3_rho : pt3 rho = rho := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [pt3, rho, diagonal_apply]
  by_cases h : (a, b, c') = (a', b', c)
  · have : a = a' ∧ b = b' ∧ c = c' := by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.symm⟩
    simp [this]
  · have h' : ¬ ((a, b, c) = (a', b', c')) := by
      rintro h2
      apply h
      simp only [Prod.mk.injEq] at h2 ⊢
      exact ⟨h2.1, h2.2.1, h2.2.2.symm⟩
    simp [h, h']

/-- PPT across all three cuts. -/
theorem rho_ppt :
    (pt1 rho).PosSemidef ∧ (pt2 rho).PosSemidef ∧ (pt3 rho).PosSemidef := by
  rw [pt1_rho, pt2_rho, pt3_rho]
  exact ⟨rho_posSemidef, rho_posSemidef, rho_posSemidef⟩

/-- The computational product-basis projector at `p`. -/
noncomputable def basisProj (p : Idx) : Matrix Idx Idx ℂ :=
  vecMulVec (Pi.single p 1) (star (Pi.single p 1))

theorem basisProj_posSemidef (p : Idx) : (basisProj p).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- Any diagonal matrix is the weighted sum of basis projectors. -/
theorem diagonal_eq_sum_basisProj (v : Idx → ℝ) :
    diagonal (fun p => (v p : ℂ)) = ∑ p, (v p : ℂ) • basisProj p := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
      basisProj, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp only [diagonal_apply, h, if_false, Matrix.sum_apply, Matrix.smul_apply,
      basisProj, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    symm
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = i
    · subst hb
      simp [show ¬ j = b from fun e => h e.symm]
    · simp [show ¬ i = b from fun e => hb e.symm]

/-- `ρ` is an explicit convex combination of product-basis projectors
(weights `w`, nonnegative, summing to one): fully separable. -/
theorem rho_separable_form :
    rho = ∑ p, (w p : ℂ) • basisProj p :=
  diagonal_eq_sum_basisProj w

/-- The white-noise level in the brief. -/
noncomputable def lam0 : ℝ := 1 - 1 / Real.sqrt 2

theorem lam0_mem : 0 ≤ lam0 ∧ lam0 ≤ 1 := by
  constructor
  · rw [lam0]
    have h : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.one_le_sqrt]; norm_num
    have : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h
    linarith
  · rw [lam0]
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith

/-- Weights of the white-noise mixture at `λ₀`. -/
noncomputable def mixW (p : Idx) : ℝ := (1 - lam0) * w p + lam0 / 8

theorem mixW_nonneg (p : Idx) : 0 ≤ mixW p := by
  unfold mixW
  have h := lam0_mem
  apply add_nonneg
  · exact mul_nonneg (by linarith [h.2]) (w_nonneg p)
  · exact div_nonneg h.1 (by norm_num)

theorem mixW_sum : ∑ p, mixW p = 1 := by
  unfold mixW
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, w_sum]
  simp [Finset.sum_const, Finset.card_univ]
  ring

/-- The white-noise mixture at `λ₀` equals the diagonal matrix with
weights `mixW`. -/
theorem mixture_eq_diagonal :
    (1 - lam0 : ℝ) • rho + (lam0 / 8 : ℝ) • (1 : Matrix Idx Idx ℂ)
      = diagonal fun p => (mixW p : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [rho, mixW]
  · simp [rho, h]

/-- Hence the mixture at `λ₀` is an explicit convex combination of
the eight computational product-basis projectors (weights `mixW`,
nonnegative, summing to one): fully separable for this state. -/
theorem mixture_separable_form :
    (1 - lam0 : ℝ) • rho + (lam0 / 8 : ℝ) • (1 : Matrix Idx Idx ℂ)
      = ∑ p, (mixW p : ℂ) • basisProj p := by
  rw [mixture_eq_diagonal]
  exact diagonal_eq_sum_basisProj mixW

#print axioms rho_posSemidef
#print axioms rho_trace
#print axioms rho_rank
#print axioms rho_ppt
#print axioms rho_separable_form
#print axioms mixW_sum
#print axioms mixture_separable_form

end RankFourPPTWhiteNoise
