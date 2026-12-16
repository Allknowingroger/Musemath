import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# The cyclic Golay generator and its twelve shifts

Explicitly non-progress subcase of
`golay-logical-zero-five-cnot-layers`: whether five CNOT layers
with at most 44 CNOTs can prepare the logical zero is untouched.

What is proved here is the elementary coding-theoretic input.
The generator polynomial
`g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11`
has support `{0, 2, 4, 5, 6, 10, 11}`, hence weight `7` and
degree `11`.  Its twelve shifts `x^j g(x)`, `0 ≤ j ≤ 11`, lie in
coordinates `0, …, 22`, each has weight `7`, and they are linearly
independent over `ZMod 2`: the highest coordinate of the `j`-th
shift is `11 + j`, and these highest coordinates are distinct, so
the family is triangular.  Hence the code they span in
`Fin 23 → ZMod 2` has dimension `12`.
-/

namespace GolayGenerator

/-- Support of the Golay generator polynomial `g`. -/
def supp : Finset ℕ := {0, 2, 4, 5, 6, 10, 11}

/-- Support of the shift `x^j g(x)`. -/
def shift (j : ℕ) : Finset ℕ := supp.image (· + j)

theorem supp_card : supp.card = 7 := by decide

theorem mem_supp {n : ℕ} :
    n ∈ supp ↔ n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 := by
  simp [supp]

theorem mem_shift {j n : ℕ} : n ∈ shift j ↔ ∃ m ∈ supp, m + j = n := by
  simp [shift]

/-- Every shift still has weight `7`. -/
theorem shift_card (j : ℕ) : (shift j).card = 7 := by
  rw [shift, Finset.card_image_of_injective _ (fun a b h => by omega), supp_card]

/-- The shifts by `j ≤ 11` fit in the 23 coordinates. -/
theorem shift_subset_range {j : ℕ} (hj : j ≤ 11) :
    shift j ⊆ Finset.range 23 := by
  intro n hn
  rw [mem_shift] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  rw [mem_supp] at hm
  simp only [Finset.mem_range]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The lowest coordinate of the `j`-th shift is `j` itself. -/
theorem shift_min_mem (j : ℕ) : j ∈ shift j := by
  rw [mem_shift]
  exact ⟨0, by decide, by simp⟩

/-- The highest coordinate of the `j`-th shift is `11 + j`. -/
theorem shift_top_mem (j : ℕ) : 11 + j ∈ shift j := by
  rw [mem_shift]
  exact ⟨11, by decide, by ring⟩

theorem le_shift_top {j n : ℕ} (hn : n ∈ shift j) : n ≤ 11 + j := by
  rw [mem_shift] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  rw [mem_supp] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The `j`-th shifted codeword, as a vector over `ZMod 2`. -/
def vec (j : Fin 12) : Fin 23 → ZMod 2 :=
  fun i => if (i : ℕ) ∈ shift (j : ℕ) then 1 else 0

theorem vec_apply {j : Fin 12} {i : Fin 23} :
    vec j i = if (i : ℕ) ∈ shift (j : ℕ) then 1 else 0 := rfl

/-- The twelve shifted codewords are linearly independent over
`ZMod 2`, by triangularity in their highest coordinates `11 + j`. -/
theorem vec_linearIndependent : LinearIndependent (ZMod 2) vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  -- Take the largest index occurring with a nonzero coefficient.
  set S := Finset.univ.filter (fun k => g k ≠ 0) with hS
  have hne : S.Nonempty := ⟨j, by simp [hS, hj]⟩
  set m := S.max' hne with hm
  have hmS : m ∈ S := S.max'_mem hne
  have hgm : g m ≠ 0 := by simpa [hS] using hmS
  have hmax : ∀ k : Fin 12, m < k → g k = 0 := by
    intro k hk
    by_contra hk0
    have hkS : k ∈ S := by simp [hS, hk0]
    exact absurd (S.le_max' k hkS) (not_le.mpr hk)
  -- Evaluate the vanishing combination at coordinate `11 + m`.
  have hcoord : (11 + (m : ℕ)) < 23 := by have := m.isLt; omega
  have heval := congrFun hg ⟨11 + (m : ℕ), hcoord⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single m] at heval
  · -- The surviving term is `g m * 1`.
    rw [vec_apply, if_pos (shift_top_mem (m : ℕ)), mul_one] at heval
    exact hgm heval
  · intro k _ hkm
    rcases lt_trichotomy k m with hlt | heq | hgt
    · -- For `k < m`, coordinate `11 + m` is above the `k`-th shift.
      have hnot : (11 + (m : ℕ)) ∉ shift (k : ℕ) := by
        intro hmem
        have hle := le_shift_top hmem
        have : (k : ℕ) < (m : ℕ) := hlt
        omega
      rw [vec_apply, if_neg hnot, mul_zero]
    · exact absurd heq hkm
    · rw [hmax k hgt, zero_mul]
  · intro hmuniv
    exact absurd (Finset.mem_univ m) hmuniv

/-- Hence the code spanned by the twelve shifts has dimension `12`. -/
theorem finrank_span_vec :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range vec)) = 12 := by
  rw [finrank_span_eq_card vec_linearIndependent]
  simp

end GolayGenerator

#print axioms GolayGenerator.shift_card
#print axioms GolayGenerator.vec_linearIndependent
#print axioms GolayGenerator.finrank_span_vec
