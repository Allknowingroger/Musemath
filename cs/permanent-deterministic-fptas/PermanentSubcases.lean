import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Non-progress subcases for `permanent-deterministic-fptas`, under own
explicit definitions.  The posed question -- a deterministic FPTAS for
the permanent of nonnegative matrices (catalogue known: randomised
FPRAS of Jerrum--Sinclair--Vigoda 2004; deterministic approximations
only within exponential-type factors) -- is untouched.  What is proved
here is only the elementary permanent calculus around it: nonnegativity,
row/column scaling (the invariance behind Sinkhorn-type normalisation),
transpose invariance, diagonal/all-ones/rank-one permanents, the
row-sum-product upper bound, single-permutation-term lower bounds, and
multiplicative error chaining.
-/

open Finset

namespace PermanentSubcases

variable {n : ℕ}

/-- The permanent of a square real matrix, as a sum over permutations. -/
noncomputable def per (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

theorem per_nonneg {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ per A :=
  Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun i _ => hA i _

theorem per_zero_row {A : Fin n → Fin n → ℝ} {i₀ : Fin n}
    (h : ∀ j, A i₀ j = 0) : per A = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (h (σ i₀))

/-- Scaling rows multiplies the permanent by the product of the row
factors: the invariance that makes row/column normalisation harmless
for relative approximation. -/
theorem per_row_smul (r : Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    per (fun i j => r i * A i j) = (∏ i, r i) * per A := by
  unfold per
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]

/-- Scaling columns multiplies the permanent by the product of the
column factors. -/
theorem per_col_smul (c : Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    per (fun i j => A i j * c j) = (∏ j, c j) * per A := by
  unfold per
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ c, mul_comm]

theorem per_transpose (A : Fin n → Fin n → ℝ) :
    per (fun i j => A j i) = per A := by
  unfold per
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
  intro σ
  simpa using Equiv.prod_comp σ (fun j => A j (σ⁻¹ j))

theorem per_diagonal (d : Fin n → ℝ) :
    per (fun i j => if i = j then d i else 0) = ∏ i, d i := by
  unfold per
  rw [Finset.sum_eq_single 1]
  · apply Finset.prod_congr rfl
    intro i _
    simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
  · simp

theorem per_one : per (fun _ _ : Fin n => (1 : ℝ)) = (Nat.factorial n : ℝ) := by
  unfold per
  simp [Fintype.card_perm]

theorem per_rankOne (a b : Fin n → ℝ) :
    per (fun i j => a i * b j) = (Nat.factorial n : ℝ) * ((∏ i, a i) * ∏ j, b j) := by
  unfold per
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, a i * b (σ i)) = (∏ i, a i) * ∏ j, b j := by
    intro σ
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ b]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  simp [Fintype.card_perm, mul_comm, mul_assoc]

/-- Any single permutation term is a lower bound for the permanent of a
nonnegative matrix. -/
theorem perm_term_le_per {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (σ : Equiv.Perm (Fin n)) : (∏ i, A i (σ i)) ≤ per A :=
  Finset.single_le_sum
    (fun τ _ => Finset.prod_nonneg fun i _ => hA i (τ i))
    (Finset.mem_univ σ)

/-- In particular the diagonal product is a lower bound. -/
theorem diag_prod_le_per {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (∏ i, A i i) ≤ per A := by
  simpa using perm_term_le_per hA 1

/-- The permanent is at most the product of the row sums: expanding the
product of row sums gives every permutation term plus further
nonnegative terms. -/
theorem per_le_prod_row_sum {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    per A ≤ ∏ i, ∑ j, A i j := by
  rw [Fintype.prod_sum]
  have hinj : Function.Injective
      (fun σ : Equiv.Perm (Fin n) => fun i => σ i) :=
    fun σ τ h => Equiv.ext fun i => congrFun h i
  have himg : per A = ∑ f ∈ Finset.univ.image
        (fun σ : Equiv.Perm (Fin n) => fun i => σ i), ∏ i, A i (f i) := by
    unfold per
    rw [Finset.sum_image (fun σ _ τ _ h => hinj h)]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f _
    simp
  · intro f _ _
    exact Finset.prod_nonneg fun i _ => hA i (f i)

/-- Multiplicative approximation errors chain multiplicatively: an
`(1 ± ε)` approximation of an `(1 ± δ)` approximation is an
`(1 ± ε)(1 ± δ)` approximation of the original value. -/
theorem approx_chain {a x y ε δ : ℝ}
    (_ha : 0 ≤ a) (_hε : 0 ≤ ε) (hδ : 0 ≤ δ) (_hε1 : ε ≤ 1) (hδ1 : δ ≤ 1)
    (hx1 : (1 - ε) * a ≤ x) (hx2 : x ≤ (1 + ε) * a)
    (hy1 : (1 - δ) * x ≤ y) (hy2 : y ≤ (1 + δ) * x) :
    (1 - ε) * (1 - δ) * a ≤ y ∧ y ≤ (1 + ε) * (1 + δ) * a := by
  constructor
  · calc (1 - ε) * (1 - δ) * a = (1 - δ) * ((1 - ε) * a) := by ring
      _ ≤ (1 - δ) * x :=
          mul_le_mul_of_nonneg_left hx1 (by linarith)
      _ ≤ y := hy1
  · calc y ≤ (1 + δ) * x := hy2
      _ ≤ (1 + δ) * ((1 + ε) * a) :=
          mul_le_mul_of_nonneg_left hx2 (by linarith)
      _ = (1 + ε) * (1 + δ) * a := by ring

/-- Scale arithmetic: the van der Waerden factor `n ! / n ^ n` is at
most one, and `(1 + ε) ^ n` grows at least linearly in `n ε`
(Bernoulli), so an exponential-in-`n` factor is genuinely weaker than
a `(1 + ε)` factor for fixed `ε`. -/
theorem scale_window (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Nat.factorial n ≤ n ^ n ∧ 1 + n * ε ≤ (1 + ε) ^ n := by
  constructor
  · exact Nat.factorial_le_pow n
  · exact one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) n

theorem main_subcase {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ per A ∧ (∏ i, A i i) ≤ per A ∧ per A ≤ ∏ i, ∑ j, A i j ∧
      per (fun i j => A j i) = per A :=
  ⟨per_nonneg hA, diag_prod_le_per hA, per_le_prod_row_sum hA,
    per_transpose A⟩

#print axioms per_nonneg
#print axioms per_zero_row
#print axioms per_row_smul
#print axioms per_col_smul
#print axioms per_transpose
#print axioms per_diagonal
#print axioms per_one
#print axioms per_rankOne
#print axioms perm_term_le_per
#print axioms diag_prod_le_per
#print axioms per_le_prod_row_sum
#print axioms approx_chain
#print axioms scale_window
#print axioms main_subcase

end PermanentSubcases
