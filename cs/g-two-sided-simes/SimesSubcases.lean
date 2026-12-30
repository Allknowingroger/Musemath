import Mathlib.Tactic

/-!
Non-progress subcases for `g-two-sided-simes`, under own explicit
definitions. The two-sided Simes inequality for all Gaussian
correlations is untouched; no probability bound is proved here.
-/

namespace SimesSubcases

open Finset

/-- Number of p-values at most `t`. -/
noncomputable def countLE {m : ℕ} (p : Fin m → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun i => p i ≤ t).card

/-- The `k`-th Simes threshold at level `α` among `m` tests. -/
noncomputable def threshold (m : ℕ) (α : ℝ) (k : ℕ) : ℝ := k * α / m

/-- Count form of the Simes rejection event: at least `k` p-values
lie below the `k`-th threshold, for some `1 ≤ k ≤ m`. -/
def SimesReject {m : ℕ} (p : Fin m → ℝ) (α : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ k ≤ countLE p (threshold m α k)

theorem countLE_le {m : ℕ} (p : Fin m → ℝ) (t : ℝ) : countLE p t ≤ m := by
  unfold countLE
  calc (univ.filter fun i => p i ≤ t).card ≤ univ.card := card_filter_le _ _
    _ = m := by simp

theorem countLE_mono {m : ℕ} (p : Fin m → ℝ) {s t : ℝ} (h : s ≤ t) :
    countLE p s ≤ countLE p t := by
  unfold countLE
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact le_trans hi h

theorem threshold_mono {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α)
    {j k : ℕ} (h : j ≤ k) : threshold m α j ≤ threshold m α k := by
  unfold threshold
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hm.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hα

theorem threshold_le_alpha {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : k ≤ m) : threshold m α k ≤ α := by
  unfold threshold
  rw [div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
  calc (k : ℝ) * α ≤ m * α :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hα
    _ = α * m := by ring

theorem bonferroni_le_threshold {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : 1 ≤ k) : α / m ≤ threshold m α k := by
  have h := threshold_mono hm hα hk
  simpa [threshold] using h

theorem reject_of_bonferroni {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) {α : ℝ}
    (h : ∃ i, p i ≤ α / m) : SimesReject p α := by
  obtain ⟨i, hi⟩ := h
  refine ⟨1, le_refl 1, hm, ?_⟩
  unfold countLE threshold
  simp only [Nat.cast_one, one_mul]
  have hmem : i ∈ univ.filter (fun j => p j ≤ α / m) := by
    simp only [mem_filter, mem_univ, true_and]
    exact hi
  exact card_pos.mpr ⟨i, hmem⟩

theorem reject_mono_alpha {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    {α β : ℝ} (_hα : 0 ≤ α) (h : α ≤ β) (hr : SimesReject p α) :
    SimesReject p β := by
  obtain ⟨k, hk1, hkm, hk⟩ := hr
  refine ⟨k, hk1, hkm, le_trans hk ?_⟩
  apply countLE_mono
  unfold threshold
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hm.le)
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem exists_le_alpha_of_reject {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hr : SimesReject p α) : ∃ i, p i ≤ α := by
  obtain ⟨k, hk1, hkm, hk⟩ := hr
  have hpos : 0 < countLE p (threshold m α k) := lt_of_lt_of_le hk1 hk
  unfold countLE at hpos
  rw [card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  simp only [mem_filter, mem_univ, true_and] at hi
  exact ⟨i, le_trans hi (threshold_le_alpha hm hα hkm)⟩

theorem not_reject_of_forall_gt {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (h : ∀ i, α < p i) : ¬ SimesReject p α := by
  rintro ⟨k, hk1, hkm, hk⟩
  have hcount : countLE p (threshold m α k) = 0 := by
    unfold countLE
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _
    exact not_le.mpr (lt_of_le_of_lt (threshold_le_alpha hm hα hkm) (h i))
  omega

theorem reject_of_alpha_ge_one {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp : ∀ i, p i ≤ 1) {α : ℝ} (hα : 1 ≤ α) : SimesReject p α := by
  refine ⟨m, hm, le_refl m, ?_⟩
  have hth : (1 : ℝ) ≤ threshold m α m := by
    unfold threshold
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    calc (1 : ℝ) * m = m := one_mul _
      _ = m * 1 := by ring
      _ ≤ m * α := mul_le_mul_of_nonneg_left hα (by positivity)
  unfold countLE
  have : univ.filter (fun i => p i ≤ threshold m α m) = univ := by
    apply eq_univ_of_forall
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact le_trans (hp i) hth
  rw [this]
  simp

theorem countLE_perm {m : ℕ} (p : Fin m → ℝ) (e : Equiv.Perm (Fin m)) (t : ℝ) :
    countLE (p ∘ e) t = countLE p t := by
  unfold countLE
  apply card_bij (fun i _ => e i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    exact ⟨e.symm j, by simpa using hj, by simp⟩

theorem reject_perm {m : ℕ} (p : Fin m → ℝ) (e : Equiv.Perm (Fin m)) (α : ℝ) :
    SimesReject (p ∘ e) α ↔ SimesReject p α := by
  unfold SimesReject
  constructor <;> rintro ⟨k, hk1, hkm, hk⟩ <;> refine ⟨k, hk1, hkm, ?_⟩
  · rwa [countLE_perm] at hk
  · rwa [countLE_perm]

/-- Two-sided p-value shadow: a tail function of `|z|` is unchanged
by flipping the sign of `z`. -/
theorem two_sided_sign_flip (g : ℝ → ℝ) (z : ℝ) : g |(-z)| = g |z| := by
  rw [abs_neg]

theorem abs_corr_le_one_of_sq_le {ρ : ℝ} (h : ρ ^ 2 ≤ 1) : |ρ| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (ρ + 1), sq_nonneg (ρ - 1)]

theorem scale_window {α : ℝ} (hα : 0 < α) :
    α / 4 < α / 2 ∧ α / 2 < 3 * α / 4 ∧ 3 * α / 4 < α := by
  constructor <;> [skip; constructor] <;> linarith

theorem main_subcase {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (h : ∃ i, p i ≤ α / m) :
    SimesReject p α ∧ SimesReject p β ∧ ∃ i, p i ≤ α := by
  have hr := reject_of_bonferroni hm p h
  exact ⟨hr, reject_mono_alpha hm p hα hαβ hr,
    exists_le_alpha_of_reject hm p hα hr⟩

#print axioms countLE_le
#print axioms countLE_mono
#print axioms threshold_mono
#print axioms threshold_le_alpha
#print axioms bonferroni_le_threshold
#print axioms reject_of_bonferroni
#print axioms reject_mono_alpha
#print axioms exists_le_alpha_of_reject
#print axioms not_reject_of_forall_gt
#print axioms reject_of_alpha_ge_one
#print axioms countLE_perm
#print axioms reject_perm
#print axioms two_sided_sign_flip
#print axioms abs_corr_le_one_of_sq_le
#print axioms scale_window
#print axioms main_subcase

end SimesSubcases
