import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `knuth-mod3-conjecture` (Knuth's
conjecture: circuit size of MOD3 is exactly
`3n - 5 - [(n + r) ≡ 0 mod 3]`.  Catalogue known: upper bound
`3n - 5 - [(n + r) ≡ 0]` for all `n`; lower bound `2.5n - O(1)`;
exact for `n ≤ 6` and `n = 7, r = 2` claimed).

Own explicit definitions only: `mod3Fn n r x` holds when the number
of true coordinates of `x : Fin n → Bool` is congruent to `r`
modulo `3`.  Proved here are only elementary shadows: the all-false
and all-true values, permutation invariance, flipping one
coordinate always destroys the property (full sensitivity),
restriction to the first `n` coordinates shifts the residue, the
three fibres partition the cube so their cardinalities sum to
`2 ^ n`, every residue occurs when `n ≥ 2`, and arithmetic for the
conjectured size formula.  No circuit is constructed and no lower
bound is proved; the posed target is untouched.
-/

namespace Mod3Subcases

/-- Number of true coordinates. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

/-- Own explicit MOD3 shadow: weight congruent to `r` mod `3`. -/
def mod3Fn {n : ℕ} (r : ℕ) (x : Fin n → Bool) : Prop :=
  weight x % 3 = r % 3

instance {n r : ℕ} (x : Fin n → Bool) : Decidable (mod3Fn r x) := by
  unfold mod3Fn; infer_instance

theorem weight_le {n : ℕ} (x : Fin n → Bool) : weight x ≤ n := by
  unfold weight
  calc ∑ i, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by split <;> omega
    _ = n := by simp

theorem weight_const_false {n : ℕ} :
    weight (fun _ : Fin n => false) = 0 := by
  simp [weight]

theorem weight_const_true {n : ℕ} :
    weight (fun _ : Fin n => true) = n := by
  simp [weight]

theorem mod3Fn_const_false {n r : ℕ} :
    mod3Fn r (fun _ : Fin n => false) ↔ r % 3 = 0 := by
  simp [mod3Fn, weight_const_false, eq_comm]

theorem mod3Fn_const_true {n r : ℕ} :
    mod3Fn r (fun _ : Fin n => true) ↔ n % 3 = r % 3 := by
  simp [mod3Fn, weight_const_true]

/-- Permuting coordinates preserves the weight. -/
theorem weight_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    (x : Fin n → Bool) : weight (x ∘ e) = weight x := by
  unfold weight
  exact Fintype.sum_equiv e _ _ fun i => rfl

theorem mod3Fn_comp_equiv {n r : ℕ} (e : Fin n ≃ Fin n)
    (x : Fin n → Bool) :
    mod3Fn r (x ∘ e) ↔ mod3Fn r x := by
  simp [mod3Fn, weight_comp_equiv]

/-- Flipping one coordinate changes the weight by exactly one. -/
theorem weight_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    weight (Function.update x i (!(x i))) =
      if x i then weight x - 1 else weight x + 1 := by
  have key := Finset.add_sum_erase Finset.univ
    (fun j => if x j then 1 else 0) (Finset.mem_univ i)
  have key2 := Finset.add_sum_erase Finset.univ
    (fun j => if Function.update x i (!(x i)) j then 1 else 0)
    (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i,
        (if Function.update x i (!(x i)) j then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if x j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update, hji]
  have hwx : weight x = (if x i then 1 else 0) +
      ∑ j ∈ Finset.univ.erase i, (if x j then 1 else 0) := key.symm
  have hwu : weight (Function.update x i (!(x i))) =
      (if !(x i) then 1 else 0) +
      ∑ j ∈ Finset.univ.erase i, (if x j then 1 else 0) := by
    unfold weight
    rw [← key2, herase]
    simp only [Function.update_self]
  cases hxi : x i <;> simp [hxi] at hwx hwu ⊢ <;> omega

/-- Full sensitivity: flipping any coordinate destroys MOD3. -/
theorem not_mod3Fn_flip {n r : ℕ} (x : Fin n → Bool) (i : Fin n)
    (h : mod3Fn r x) :
    ¬ mod3Fn r (Function.update x i (!(x i))) := by
  intro h'
  unfold mod3Fn at h h'
  rw [weight_flip] at h'
  by_cases hi : x i <;> simp [hi] at h'
  · have hw : 1 ≤ weight x := by
      unfold weight
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i) |>.trans_eq' (by simp [hi])
    omega
  · omega

/-- Every coordinate is essential (for `n ≥ 1`, at the all-false
input when `r ≡ 0`, and in general by full sensitivity once some
input satisfies the function). -/
theorem exists_flip_ne {n r : ℕ} (x : Fin n → Bool) (i : Fin n)
    (h : mod3Fn r x) :
    mod3Fn r x ∧ ¬ mod3Fn r (Function.update x i (!(x i))) :=
  ⟨h, not_mod3Fn_flip x i h⟩

/-- Restriction: weight on `Fin (n+1)` splits off the last
coordinate. -/
theorem weight_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    weight x = weight (fun i : Fin n => x i.castSucc) +
      (if x (Fin.last n) then 1 else 0) := by
  unfold weight
  rw [Fin.sum_univ_castSucc]

theorem mod3Fn_succ {n r : ℕ} (x : Fin (n + 1) → Bool) :
    mod3Fn r x ↔
      weight (fun i : Fin n => x i.castSucc) % 3 =
        (r + 3 - (if x (Fin.last n) then 1 else 0)) % 3 := by
  unfold mod3Fn
  rw [weight_succ]
  cases hl : x (Fin.last n)
  · simp
  · simp; omega

/-- The three fibres are pairwise disjoint. -/
theorem fibres_disjoint {n : ℕ} {r s : ℕ}
    (h : r % 3 ≠ s % 3) :
    Disjoint {x : Fin n → Bool | mod3Fn r x}
      {x : Fin n → Bool | mod3Fn s x} := by
  rw [Set.disjoint_left]
  rintro x hx hx'
  exact h (hx.symm.trans hx')

/-- The three fibres cover the cube. -/
theorem fibres_cover {n : ℕ} (x : Fin n → Bool) :
    mod3Fn 0 x ∨ mod3Fn 1 x ∨ mod3Fn 2 x := by
  unfold mod3Fn
  have h := Nat.mod_lt (weight x) (by norm_num : 0 < 3)
  omega

/-- Fibre cardinalities sum to `2 ^ n`. -/
theorem card_fibres_sum {n : ℕ} :
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 0 x)).card +
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 1 x)).card +
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 2 x)).card =
      2 ^ n := by
  have hpart : ∀ x : Fin n → Bool,
      (if mod3Fn 0 x then 1 else 0) + (if mod3Fn 1 x then 1 else 0) +
        (if mod3Fn 2 x then 1 else 0) = 1 := by
    intro x
    unfold mod3Fn
    have h := Nat.mod_lt (weight x) (by norm_num : 0 < 3)
    have hcases : weight x % 3 = 0 ∨ weight x % 3 = 1 ∨
        weight x % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  calc (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 0 x)).card +
        (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 1 x)).card +
        (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 2 x)).card
      = ∑ x : Fin n → Bool, ((if mod3Fn 0 x then 1 else 0) +
          (if mod3Fn 1 x then 1 else 0) +
          (if mod3Fn 2 x then 1 else 0)) := by
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ _x : Fin n → Bool, 1 :=
        Finset.sum_congr rfl fun x _ => hpart x
    _ = 2 ^ n := by simp

/-- Every residue occurs when `n ≥ 2`. -/
theorem exists_mod3Fn {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∃ x : Fin n → Bool, mod3Fn r x := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp
  have h0 : mod3Fn 0 (fun _ : Fin n => false) := by
    simp [mod3Fn, weight_const_false]
  have h1 : mod3Fn 1 (Function.update (fun _ : Fin n => false) i true) := by
    have hw : weight (Function.update (fun _ : Fin n => false) i true) = 1 := by
      have := weight_flip (fun _ : Fin n => false) i
      simpa [weight_const_false] using this
    simp [mod3Fn, hw]
  have h2 : mod3Fn 2
      (Function.update (Function.update (fun _ : Fin n => false) i true)
        j true) := by
    have hw1 : weight (Function.update (fun _ : Fin n => false) i true) = 1 := by
      have := weight_flip (fun _ : Fin n => false) i
      simpa [weight_const_false] using this
    have hflip := weight_flip
      (Function.update (fun _ : Fin n => false) i true) j
    have hjv : (Function.update (fun _ : Fin n => false) i true) j =
        false := by rw [Function.update_of_ne (Ne.symm hij)]
    rw [hjv, hw1] at hflip
    simp only [Bool.not_false] at hflip
    simp [mod3Fn, hflip]
  have hr := Nat.mod_lt r (by norm_num : 0 < 3)
  interval_cases h : r % 3
  · exact ⟨_, by simpa [mod3Fn, h] using h0⟩
  · exact ⟨_, by simpa [mod3Fn, h] using h1⟩
  · exact ⟨_, by simpa [mod3Fn, h] using h2⟩

/-- Arithmetic of the conjectured size `3n - 5 - δ`, `δ ∈ {0,1}`:
it is below `3n` and above `2n` once `n ≥ 7`, so the gap to the
`2.5n` lower-bound scale is genuinely linear. -/
theorem conjectured_window {n δ : ℕ} (hδ : δ ≤ 1) (hn : 7 ≤ n) :
    2 * n < 3 * n - 5 - δ ∧ 3 * n - 5 - δ < 3 * n := by
  omega

theorem conjectured_gap {n δ : ℕ} (hδ : δ ≤ 1) (hn : 16 ≤ n) :
    5 * n / 2 < 3 * n - 5 - δ := by
  omega

theorem main_subcase {n : ℕ} (hn : 2 ≤ n) :
    (∀ r : ℕ, ∃ x : Fin n → Bool, mod3Fn r x) ∧
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 0 x)).card +
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 1 x)).card +
    (Finset.univ.filter (fun x : Fin n → Bool => mod3Fn 2 x)).card =
      2 ^ n ∧
    (∀ (r : ℕ) (x : Fin n → Bool) (i : Fin n), mod3Fn r x →
      ¬ mod3Fn r (Function.update x i (!(x i)))) :=
  ⟨exists_mod3Fn hn, card_fibres_sum,
    fun _r x i h => not_mod3Fn_flip x i h⟩

#print axioms weight_le
#print axioms mod3Fn_const_false
#print axioms mod3Fn_const_true
#print axioms mod3Fn_comp_equiv
#print axioms weight_flip
#print axioms not_mod3Fn_flip
#print axioms mod3Fn_succ
#print axioms fibres_disjoint
#print axioms fibres_cover
#print axioms card_fibres_sum
#print axioms exists_mod3Fn
#print axioms conjectured_window
#print axioms conjectured_gap
#print axioms main_subcase

end Mod3Subcases
