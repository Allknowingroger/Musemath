import Mathlib.Tactic

/-!
# g-l1-low-rank-constant-factor — non-progress subcases (entry 559)

Own explicit definitions, explicitly non-progress.  The posed
question — a constant-factor entrywise `ℓ₁` rank-`k`
approximation algorithm with variable `k`, catalogue known
`poly(k)·log` factors (Song–Woodruff–Zhong) — is untouched.
No algorithm and no lower bound is given here.

Proved shadows: the entrywise `ℓ₁` norm and distance basics
(nonnegativity, symmetry, triangle inequality, entry and row
bounds, `ℓ₁`/`ℓ₂` comparison), factorisation rank basics
(rank zero, monotonicity, addition, scaling, transpose, outer
products), the zero matrix is the unique rank-zero
approximant, and constant-factor error chaining.
-/

namespace L1RankSubcases

open Finset

variable {m n : ℕ}

/-- Entrywise `ℓ₁` norm of a matrix, as a function. -/
def l1Norm (A : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, |A i j|

/-- Entrywise `ℓ₁` distance. -/
def l1Dist (A B : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j - B i j|

/-- Factorisation rank at most `k`: `A = U V` through `k`
coordinates, with `U` vanishing outside them. -/
def RankLE (k : ℕ) (A : Fin m → Fin n → ℝ) : Prop :=
  ∃ U : Fin m → ℕ → ℝ, ∃ V : ℕ → Fin n → ℝ,
    (∀ i t, k ≤ t → U i t = 0) ∧
    ∀ i j, A i j = ∑ t ∈ Finset.range k, U i t * V t j

theorem l1Norm_nonneg (A : Fin m → Fin n → ℝ) : 0 ≤ l1Norm A :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_nonneg (A B : Fin m → Fin n → ℝ) : 0 ≤ l1Dist A B :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_self (A : Fin m → Fin n → ℝ) : l1Dist A A = 0 := by
  simp [l1Dist]

theorem l1Dist_symm (A B : Fin m → Fin n → ℝ) :
    l1Dist A B = l1Dist B A := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_sub_comm]

theorem l1Dist_triangle (A B C : Fin m → Fin n → ℝ) :
    l1Dist A C ≤ l1Dist A B + l1Dist B C := by
  rw [l1Dist, l1Dist, l1Dist, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h : A i j - C i j = (A i j - B i j) + (B i j - C i j) := by ring
  rw [h]
  exact abs_add_le _ _

theorem abs_entry_le_l1Dist (A B : Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin n) : |A i j - B i j| ≤ l1Dist A B := by
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => ∑ j, |A i j - B i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Finset.mem_univ i))
  exact Finset.single_le_sum
    (f := fun j => |A i j - B i j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j)

theorem exists_row_le_average (A B : Fin m → Fin n → ℝ)
    (hm : 0 < m) :
    ∃ i, (m : ℝ) * (∑ j, |A i j - B i j|) ≤ l1Dist A B := by
  by_contra h
  push Not at h
  have hsum : ∑ _i : Fin m, l1Dist A B
      < ∑ i, (m : ℝ) * (∑ j, |A i j - B i j|) :=
    Finset.sum_lt_sum_of_nonempty
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum] at hsum
  simp only [l1Dist] at hsum
  exact lt_irrefl _ hsum

theorem l1Norm_add_le (A B : Fin m → Fin n → ℝ) :
    l1Norm (fun i j => A i j + B i j) ≤ l1Norm A + l1Norm B := by
  rw [l1Norm, l1Norm, l1Norm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le _ _

theorem l1Norm_smul (c : ℝ) (A : Fin m → Fin n → ℝ) :
    l1Norm (fun i j => c * A i j) = |c| * l1Norm A := by
  rw [l1Norm, l1Norm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [abs_mul]

/-- `ℓ₂` mass is at most the square of the `ℓ₁` mass. -/
theorem sum_sq_le_l1Norm_sq (A : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, (A i j) ^ 2) ≤ (l1Norm A) ^ 2 := by
  have h1 : ∀ i j, (A i j) ^ 2 ≤ |A i j| * l1Norm A := by
    intro i j
    have hle : |A i j| ≤ l1Norm A := by
      have := abs_entry_le_l1Dist A (fun _ _ => 0) i j
      simpa [l1Dist, l1Norm] using this
    calc (A i j) ^ 2 = |A i j| * |A i j| := by
            rw [sq, ← abs_mul, abs_mul_self]
      _ ≤ |A i j| * l1Norm A :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  calc (∑ i, ∑ j, (A i j) ^ 2)
      ≤ ∑ i, ∑ j, |A i j| * l1Norm A :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => h1 i j
    _ = (l1Norm A) ^ 2 := by
        rw [sq, l1Norm, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]

theorem rankLE_zero_iff (A : Fin m → Fin n → ℝ) :
    RankLE 0 A ↔ ∀ i j, A i j = 0 := by
  constructor
  · rintro ⟨U, V, -, hA⟩ i j
    simp [hA i j]
  · intro hA
    exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => rfl,
      fun i j => by simp [hA i j]⟩

theorem rankLE_mono {k k' : ℕ} (h : k ≤ k')
    {A : Fin m → Fin n → ℝ} (hA : RankLE k A) : RankLE k' A := by
  obtain ⟨U, V, hU, hrep⟩ := hA
  refine ⟨U, V, fun i t ht => hU i t (le_trans h ht), fun i j => ?_⟩
  rw [hrep i j]
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro t _ ht'
  simp only [Finset.mem_range, not_lt] at ht'
  rw [hU i t ht', zero_mul]

theorem rankLE_add {k l : ℕ} {A B : Fin m → Fin n → ℝ}
    (hA : RankLE k A) (hB : RankLE l B) :
    RankLE (k + l) (fun i j => A i j + B i j) := by
  obtain ⟨U, V, hU, hrepA⟩ := hA
  obtain ⟨U', V', hU', hrepB⟩ := hB
  refine ⟨fun i t => if t < k then U i t else U' i (t - k),
    fun t j => if t < k then V t j else V' (t - k) j,
    fun i t ht => by
      dsimp only
      rw [if_neg (by omega)]
      exact hU' i (t - k) (by omega),
    fun i j => ?_⟩
  rw [Finset.sum_range_add]
  have e1 : (∑ t ∈ Finset.range k,
        (if t < k then U i t else U' i (t - k)) *
          (if t < k then V t j else V' (t - k) j))
      = ∑ t ∈ Finset.range k, U i t * V t j := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_range] at ht
    rw [if_pos ht, if_pos ht]
  have e2 : (∑ t ∈ Finset.range l,
        (if k + t < k then U i (k + t) else U' i (k + t - k)) *
          (if k + t < k then V (k + t) j else V' (k + t - k) j))
      = ∑ t ∈ Finset.range l, U' i t * V' t j := by
    apply Finset.sum_congr rfl
    intro t _
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2 <;> omega
  rw [e1, e2, ← hrepA i j, ← hrepB i j]

theorem rankLE_smul {k : ℕ} (c : ℝ) {A : Fin m → Fin n → ℝ}
    (hA : RankLE k A) : RankLE k (fun i j => c * A i j) := by
  obtain ⟨U, V, hU, hrep⟩ := hA
  refine ⟨fun i t => c * U i t, V,
    fun i t ht => by dsimp only; rw [hU i t ht, mul_zero], fun i j => ?_⟩
  dsimp only
  rw [hrep i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem rankLE_transpose {k : ℕ} {A : Fin m → Fin n → ℝ}
    (hA : RankLE k A) :
    RankLE k (fun (j : Fin n) (i : Fin m) => A i j) := by
  obtain ⟨U, V, -, hrep⟩ := hA
  refine ⟨fun j t => if t < k then V t j else 0, fun t i => U i t,
    fun j t ht => if_neg (by omega),
    fun j i => by
      dsimp only
      rw [hrep i j]
      exact Finset.sum_congr rfl fun t ht => by
        simp only [Finset.mem_range] at ht
        rw [if_pos ht]; ring⟩

theorem rankLE_one_outer (u : Fin m → ℝ) (v : Fin n → ℝ) :
    RankLE 1 (fun i j => u i * v j) := by
  refine ⟨fun i t => if t = 0 then u i else 0,
    fun t j => if t = 0 then v j else 0,
    fun i t ht => by dsimp only; rw [if_neg (by omega)], fun i j => ?_⟩
  simp

/-- The zero matrix is the unique rank-zero approximant, so
its error is exactly `‖A‖₁`. -/
theorem l1Dist_eq_l1Norm_of_rankLE_zero
    (A B : Fin m → Fin n → ℝ) (hB : RankLE 0 B) :
    l1Dist A B = l1Norm A := by
  have h0 := (rankLE_zero_iff B).mp hB
  simp [l1Dist, l1Norm, h0]

/-- Constant-factor errors chain: approximating an approximant
multiplies/adds the factors. -/
theorem error_chain {A B C : Fin m → Fin n → ℝ} {c d e : ℝ}
    (h1 : l1Dist A B ≤ c * e) (h2 : l1Dist B C ≤ d * e) :
    l1Dist A C ≤ (c + d) * e := by
  calc l1Dist A C ≤ l1Dist A B + l1Dist B C := l1Dist_triangle A B C
    _ ≤ c * e + d * e := add_le_add h1 h2
    _ = (c + d) * e := by ring

/-- Any fixed constant is eventually below `k`: the
`poly(k)·log` scale is not a constant scale. -/
theorem const_lt_nat (c : ℝ) : ∃ k : ℕ, c < k :=
  exists_nat_gt c

theorem main_subcase :
    (∀ A B : Fin m → Fin n → ℝ,
      l1Dist A B = l1Dist B A ∧ 0 ≤ l1Dist A B) ∧
    (∀ A : Fin m → Fin n → ℝ, RankLE 0 A ↔ ∀ i j, A i j = 0) ∧
    (∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
      RankLE 1 (fun i j => u i * v j)) :=
  ⟨fun A B => ⟨l1Dist_symm A B, l1Dist_nonneg A B⟩,
    fun A => rankLE_zero_iff A,
    fun u v => rankLE_one_outer u v⟩

#print axioms l1Norm_nonneg
#print axioms l1Dist_triangle
#print axioms abs_entry_le_l1Dist
#print axioms exists_row_le_average
#print axioms l1Norm_add_le
#print axioms l1Norm_smul
#print axioms sum_sq_le_l1Norm_sq
#print axioms rankLE_zero_iff
#print axioms rankLE_mono
#print axioms rankLE_add
#print axioms rankLE_smul
#print axioms rankLE_transpose
#print axioms rankLE_one_outer
#print axioms l1Dist_eq_l1Norm_of_rankLE_zero
#print axioms error_chain
#print axioms main_subcase

end L1RankSubcases
