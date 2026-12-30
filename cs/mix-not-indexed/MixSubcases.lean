import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

/-!
# MIX subcases (explicitly non-progress)

Own explicit definitions.  `InMix w` says a word over the three-letter
alphabet `Fin 3` contains each letter equally often.  Nothing here
proves or disproves that MIX is an indexed language; the posed target
is untouched.  The subcases are the elementary count, closure,
permutation, reversal and prefix-distinguishing facts that any
grammar or automaton argument must respect.
-/

namespace MixSubcases

/-- A word is in MIX when the three letter counts agree. -/
def InMix (w : List (Fin 3)) : Prop :=
  w.count 0 = w.count 1 ∧ w.count 1 = w.count 2

theorem inMix_nil : InMix [] := by simp [InMix]

theorem count_append (a : Fin 3) (u v : List (Fin 3)) :
    (u ++ v).count a = u.count a + v.count a := List.count_append

theorem inMix_append {u v : List (Fin 3)} (hu : InMix u) (hv : InMix v) :
    InMix (u ++ v) := by
  obtain ⟨h1, h2⟩ := hu; obtain ⟨h3, h4⟩ := hv
  simp only [InMix, List.count_append]
  omega

theorem inMix_reverse {w : List (Fin 3)} (h : InMix w) : InMix w.reverse := by
  obtain ⟨h1, h2⟩ := h
  simp only [InMix, List.count_reverse]
  exact ⟨h1, h2⟩

theorem inMix_perm {u v : List (Fin 3)} (h : List.Perm u v) (hu : InMix u) : InMix v := by
  obtain ⟨h1, h2⟩ := hu
  have c : ∀ a : Fin 3, v.count a = u.count a := fun a => (h.count_eq a).symm
  simp only [InMix, c]
  exact ⟨h1, h2⟩

theorem count_sum_length (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl
    · rw [List.count_cons_self,
        List.count_cons_of_ne (by decide : (0 : Fin 3) ≠ 1),
        List.count_cons_of_ne (by decide : (0 : Fin 3) ≠ 2),
        List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide : (1 : Fin 3) ≠ 0),
        List.count_cons_self,
        List.count_cons_of_ne (by decide : (1 : Fin 3) ≠ 2),
        List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide : (2 : Fin 3) ≠ 0),
        List.count_cons_of_ne (by decide : (2 : Fin 3) ≠ 1),
        List.count_cons_self, List.length_cons]; omega

theorem length_eq_three_mul_count_zero {w : List (Fin 3)} (h : InMix w) :
    w.length = 3 * w.count 0 := by
  obtain ⟨h1, h2⟩ := h
  have hsum := count_sum_length w
  omega

theorem exists_length_eq {w : List (Fin 3)} (h : InMix w) :
    ∃ n, w.length = 3 * n ∧ w.count 0 = n ∧ w.count 1 = n ∧ w.count 2 = n := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨w.count 0, length_eq_three_mul_count_zero ⟨h1, h2⟩, rfl, h1.symm, by omega⟩

theorem not_inMix_singleton (a : Fin 3) : ¬ InMix [a] := by
  fin_cases a <;> simp [InMix]

theorem inMix_abc : InMix [0, 1, 2] := by simp [InMix]

theorem count_replicate_self (n : ℕ) (a : Fin 3) :
    (List.replicate n a).count a = n := List.count_replicate_self

theorem count_replicate_of_ne {a b : Fin 3} (h : a ≠ b) (n : ℕ) :
    (List.replicate n a).count b = 0 := by simp [List.count_replicate, h]

/-- The block word `0^n 1^n 2^n` lies in MIX. -/
theorem inMix_blocks (n : ℕ) :
    InMix (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2) := by
  simp [InMix, List.count_append, List.count_replicate]

/-- Prefixes `0^j` are distinguished by the suffix `1^i 2^i`:
the concatenation is in MIX exactly when `j = i`.  Hence MIX has
infinitely many Myhill–Nerode classes (regularity obstruction shadow). -/
theorem blocks_iff (i j : ℕ) :
    InMix (List.replicate j 0 ++ List.replicate i 1 ++ List.replicate i 2) ↔ j = i := by
  simp [InMix, List.count_append, List.count_replicate]

theorem inMix_map_equiv (e : Fin 3 ≃ Fin 3) {w : List (Fin 3)} (h : InMix w) :
    InMix (w.map e) := by
  obtain ⟨h1, h2⟩ := h
  have hc : ∀ a : Fin 3, (w.map e).count (e a) = w.count a := by
    intro a
    exact List.count_map_of_injective w e e.injective a
  -- the three letters are a permutation of 0, 1, 2, so the counts
  -- of the image word are the same three numbers in some order
  have h0 : (w.map e).count 0 = w.count (e.symm 0) := by
    have := hc (e.symm 0); rwa [Equiv.apply_symm_apply] at this
  have h1' : (w.map e).count 1 = w.count (e.symm 1) := by
    have := hc (e.symm 1); rwa [Equiv.apply_symm_apply] at this
  have h2' : (w.map e).count 2 = w.count (e.symm 2) := by
    have := hc (e.symm 2); rwa [Equiv.apply_symm_apply] at this
  have key : ∀ a : Fin 3, w.count a = w.count 0 := by
    intro a
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl
    · rfl
    · exact h1.symm
    · omega
  simp [InMix, h0, h1', h2', key]

theorem count_le_length (a : Fin 3) (w : List (Fin 3)) : w.count a ≤ w.length :=
  List.count_le_length

theorem main_subcase :
    InMix ([] : List (Fin 3)) ∧
    (∀ n : ℕ, InMix (List.replicate n 0 ++ List.replicate n 1 ++
      List.replicate n 2)) ∧
    (∀ i j : ℕ, InMix (List.replicate j 0 ++ List.replicate i 1 ++
      List.replicate i 2) ↔ j = i) ∧
    (∀ w : List (Fin 3), InMix w → ∃ n, w.length = 3 * n) := by
  refine ⟨inMix_nil, inMix_blocks, blocks_iff, fun w h => ?_⟩
  obtain ⟨n, hn, -, -, -⟩ := exists_length_eq h
  exact ⟨n, hn⟩

#print axioms inMix_nil
#print axioms inMix_append
#print axioms inMix_reverse
#print axioms inMix_perm
#print axioms count_sum_length
#print axioms length_eq_three_mul_count_zero
#print axioms exists_length_eq
#print axioms not_inMix_singleton
#print axioms inMix_abc
#print axioms inMix_blocks
#print axioms blocks_iff
#print axioms inMix_map_equiv
#print axioms count_le_length
#print axioms main_subcase

end MixSubcases
