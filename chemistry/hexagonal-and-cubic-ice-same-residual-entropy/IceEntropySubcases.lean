import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Non-progress subcases for
`hexagonal-and-cubic-ice-same-residual-entropy`
(Left to Solve chemistry iteration 15, entry 605).

Own explicit definitions: residual entropy per oxygen as
`log W / N` for `W` ice-rule configurations of `N` oxygens, the
Pauling counting shadow, and local ice-rule arithmetic.  This does
**not** claim the posed problem (whether hexagonal and cubic ice
have exactly the same residual entropy; catalogue metadata:
`S_h ≥ S_c` is proved, both at least `log (3/2)`, numerically
`exp S_h = 1.5074674(38)` and `exp S_c = 1.5074660(36)`), which is
untouched.
-/

namespace IceEntropySubcases

/-- Residual entropy per oxygen (in units of Boltzmann's constant)
for `W` configurations of `N` oxygens. -/
noncomputable def entropyPer (W N : ℝ) : ℝ := Real.log W / N

/-- Pauling's estimate of the number of ice-rule configurations:
total orientations `2 ^ (2N)` times the local ice-rule fraction
`(6/16) ^ N`. -/
noncomputable def paulingW (N : ℕ) : ℝ := 2 ^ (2 * N) * (3 / 8) ^ N

theorem local_choices : Nat.choose 4 2 = 6 := by decide

theorem local_fraction : (6 : ℝ) / 16 = 3 / 8 := by norm_num

theorem pauling_eq (N : ℕ) : paulingW N = (3 / 2) ^ N := by
  unfold paulingW
  rw [pow_mul]
  rw [← mul_pow]
  norm_num

theorem pauling_pos (N : ℕ) : 0 < paulingW N := by
  rw [pauling_eq]; positivity

theorem log_pauling (N : ℕ) :
    Real.log (paulingW N) = N * Real.log (3 / 2) := by
  rw [pauling_eq, Real.log_pow]

theorem entropy_pauling {N : ℕ} (hN : N ≠ 0) :
    entropyPer (paulingW N) N = Real.log (3 / 2) := by
  unfold entropyPer
  rw [log_pauling]
  field_simp

theorem entropyPer_mono {W₁ W₂ N : ℝ} (hW : 0 < W₁) (h : W₁ ≤ W₂)
    (hN : 0 < N) : entropyPer W₁ N ≤ entropyPer W₂ N := by
  unfold entropyPer
  exact div_le_div_of_nonneg_right (Real.log_le_log hW h) hN.le

/-- Two stackings with the same configuration count per oxygen have
the same residual entropy per oxygen. -/
theorem entropyPer_congr {W₁ W₂ N : ℝ} (h : W₁ = W₂) :
    entropyPer W₁ N = entropyPer W₂ N := by rw [h]

theorem entropyPer_diff {W₁ W₂ N : ℝ} (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    entropyPer W₁ N - entropyPer W₂ N
      = Real.log (W₁ / W₂) / N := by
  unfold entropyPer
  rw [Real.log_div h₁.ne' h₂.ne']
  ring

theorem entropyPer_mul {W₁ W₂ N : ℝ} (h₁ : W₁ ≠ 0) (h₂ : W₂ ≠ 0) :
    entropyPer (W₁ * W₂) N = entropyPer W₁ N + entropyPer W₂ N := by
  unfold entropyPer
  rw [Real.log_mul h₁ h₂]
  ring

theorem entropyPer_pow {W : ℝ} {k : ℕ} {N : ℝ} :
    entropyPer (W ^ k) N = k * entropyPer W N := by
  unfold entropyPer
  rw [Real.log_pow]
  ring

theorem entropyPer_nonneg {W N : ℝ} (hW : 1 ≤ W) (hN : 0 < N) :
    0 ≤ entropyPer W N := by
  unfold entropyPer
  exact div_nonneg (Real.log_nonneg hW) hN.le

theorem entropyPer_le {W M N : ℝ} (hW : 0 < W) (h : W ≤ M ^ N)
    (hN : 0 < N) (hM : 0 < M) :
    entropyPer W N ≤ Real.log M := by
  unfold entropyPer
  rw [div_le_iff₀ hN]
  calc Real.log W ≤ Real.log (M ^ N) := Real.log_le_log hW h
    _ = N * Real.log M := by
        rw [Real.log_rpow hM]
    _ = Real.log M * N := by ring

/-- Local ice rule: two protons near, two far, out of four bonds. -/
theorem ice_rule_iff {i o : ℕ} (h : i + o = 4) :
    i = 2 ↔ o = 2 := by omega

theorem ice_rule_balanced {i o : ℕ} (h : i + o = 4) :
    i = o ↔ i = 2 := by omega

theorem defect_even {i o : ℤ} (h : i + o = 4) :
    Even (i - o) := by
  use i - 2
  omega

/-- Handshake shadow: a 4-regular oxygen network on `N` vertices
has `2N` hydrogen bonds. -/
theorem bonds_of_four_regular {N E : ℕ} (h : 4 * N = 2 * E) :
    E = 2 * N := by omega

theorem orientations_total (N : ℕ) : (2 : ℝ) ^ (2 * N) = 4 ^ N := by
  rw [pow_mul]; norm_num

/-- Onsager/Pauling shadow from the catalogue: if `S_c ≤ S_h` and
both are at least `log (3/2)`, the gap is nonnegative and equality
of the entropies is equality of the gap to zero. -/
theorem gap_nonneg {Sh Sc : ℝ} (h : Sc ≤ Sh) : 0 ≤ Sh - Sc := by
  linarith

theorem eq_iff_gap_zero {Sh Sc : ℝ} : Sh = Sc ↔ Sh - Sc = 0 := by
  constructor <;> intro h <;> linarith

theorem catalogue_window :
    (1.5 : ℝ) < (15074660 / 10000000 : ℝ) ∧ (15074660 / 10000000 : ℝ) < (15074674 / 10000000 : ℝ)
      ∧ (15074674 / 10000000 : ℝ) < (151 / 100 : ℝ)
      ∧ (15074674 / 10000000 : ℝ) - (15074660 / 10000000 : ℝ) = (14 / 10000000 : ℝ) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem exp_entropy_pow {W N : ℝ} (hW : 0 < W) {k : ℕ}
    (hk : (k : ℝ) = N) (hN : N ≠ 0) :
    (Real.exp (entropyPer W N)) ^ k = W := by
  unfold entropyPer
  rw [← Real.exp_nat_mul]
  rw [hk]
  field_simp
  exact Real.exp_log hW

theorem scale_window :
    Nat.choose 4 2 = 6 ∧ (3 : ℝ) / 2 < (15074660 / 10000000 : ℝ)
      ∧ (14 / 10000000 : ℝ) < (1 / 100000 : ℝ) ∧ 2 * 2 = 4 :=
  ⟨by decide, by norm_num, by norm_num, by norm_num⟩

theorem main_subcase :
    (∀ N : ℕ, N ≠ 0 → entropyPer (paulingW N) N = Real.log (3 / 2))
      ∧ (1.5 : ℝ) < (15074660 / 10000000 : ℝ)
      ∧ Nat.choose 4 2 = 6
      ∧ ∀ N : ℕ, paulingW N = (3 / 2) ^ N := by
  exact ⟨fun N hN => entropy_pauling hN, by norm_num, local_choices,
    pauling_eq⟩

#print axioms local_choices
#print axioms local_fraction
#print axioms pauling_eq
#print axioms pauling_pos
#print axioms log_pauling
#print axioms entropy_pauling
#print axioms entropyPer_mono
#print axioms entropyPer_congr
#print axioms entropyPer_diff
#print axioms entropyPer_mul
#print axioms entropyPer_pow
#print axioms entropyPer_nonneg
#print axioms entropyPer_le
#print axioms ice_rule_iff
#print axioms ice_rule_balanced
#print axioms defect_even
#print axioms bonds_of_four_regular
#print axioms orientations_total
#print axioms gap_nonneg
#print axioms eq_iff_gap_zero
#print axioms catalogue_window
#print axioms exp_entropy_pow
#print axioms scale_window
#print axioms main_subcase

end IceEntropySubcases
