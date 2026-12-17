import Mathlib.Tactic

/-!
# A124648 subcases (explicitly non-progress)

Target H1 (open here): there exists `K` such that for all `k ≥ K`,
`2 * (bases k).card < 2 ^ k`, where `bases k` is the set of
`n ∈ [100 ^ k, 100 ^ (k + 1))` with `n ^ i` zeroless (no zero decimal
digit) for `i = 1, …, 6`.

Proved below, independently written:
* exact small cards `(bases 0).card = 10` and `(bases 1).card = 16`,
  by kernel `decide` (no `native_decide`);
* three explicit elements of `bases 2`;
* hence the required inequality fails for `k = 0, 1, 2`, so any such
  `K` satisfies `3 ≤ K` (`K_ge_three`);
* membership restated with ordinary exponents `i + 1`, `i < 6`.

Existence of `K` is untouched; this is explicitly non-progress.
-/

namespace A124648Subcases

/-- The bases of H1, exactly as in the brief. -/
def bases (k : ℕ) : Finset ℕ :=
  (Finset.Ico (100 ^ k) (100 ^ (k + 1))).filter fun n =>
    ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n ^ (i.val + 1))

theorem mem_bases_iff {k n : ℕ} :
    n ∈ bases k ↔
      100 ^ k ≤ n ∧ n < 100 ^ (k + 1) ∧
        ∀ i : ℕ, i < 6 → 0 ∉ Nat.digits 10 (n ^ (i + 1)) := by
  simp only [bases, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨h1, h2, fun i hi => h ⟨i, hi⟩⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨⟨h1, h2⟩, fun i => h i.val i.isLt⟩

set_option maxRecDepth 100000 in
theorem card_bases_zero : (bases 0).card = 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem card_bases_one : (bases 1).card = 16 := by decide

/-- Three explicit elements of `bases 2`. -/
theorem three_mem_bases_two :
    ({15314, 15483, 33736} : Finset ℕ) ⊆ bases 2 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [mem_bases_iff]
  rcases hx with rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, fun i hi => ?_⟩ <;>
    interval_cases i <;> decide

theorem card_bases_two_ge : 3 ≤ (bases 2).card := by
  have h := Finset.card_le_card three_mem_bases_two
  norm_num at h ⊢
  exact h

/-- The H1 inequality fails at `k = 0, 1, 2`. -/
theorem not_ineq_zero : ¬ 2 * (bases 0).card < 2 ^ 0 := by
  rw [card_bases_zero]; norm_num

theorem not_ineq_one : ¬ 2 * (bases 1).card < 2 ^ 1 := by
  rw [card_bases_one]; norm_num

theorem not_ineq_two : ¬ 2 * (bases 2).card < 2 ^ 2 := by
  have h := card_bases_two_ge
  omega

/-- Any threshold `K` as in H1 must satisfy `3 ≤ K`. -/
theorem K_ge_three {K : ℕ}
    (hK : ∀ k ≥ K, 2 * (bases k).card < 2 ^ k) : 3 ≤ K := by
  by_contra h
  push_neg at h
  exact not_ineq_two (hK 2 (by omega))

#print axioms mem_bases_iff
#print axioms card_bases_zero
#print axioms card_bases_one
#print axioms three_mem_bases_two
#print axioms K_ge_three

end A124648Subcases
