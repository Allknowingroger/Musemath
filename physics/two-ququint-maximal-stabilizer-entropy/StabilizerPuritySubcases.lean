import Mathlib.Tactic

/-!
# Two-ququint stabilizer purity: weak bound and basis state

Explicitly non-progress subcase of
`two-ququint-maximal-stabilizer-entropy`: whether every normalized
pure state `ψ : (ZMod 5)² → ℂ` has stabilizer purity
`P(ψ) ≥ 49/625` (equivalently order-two stabilizer Rényi entropy at
most `log (625/49)`) is untouched.

What is proved here, with `P` defined exactly as in the brief:

* for every normalized `ψ`, `P(ψ) ≥ 1/25`, from the `u = v = 0`
  term alone (that inner sum equals `1`, all terms are nonnegative);
  hence the entropy `-log P(ψ)` is at most `log 25`, weaker than the
  brief's `log (625/49)`;
* for a computational basis state `ψ = δ_a`, `P(ψ) = 1` exactly, so
  its stabilizer Rényi entropy is `0`.
-/

namespace TwoQuquintStabilizerEntropy

/-- One ququint index type. -/
abbrev F := ZMod 5

/-- Two-ququint computational-basis index. -/
abbrev Idx := F × F

/-- `ω = e^{2πi/5}`. -/
noncomputable def omega : ℂ :=
  Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)

/-- Dot product of two indices, as a natural-number exponent. -/
def dot (v x : Idx) : ℕ :=
  v.1.val * x.1.val + v.2.val * x.2.val

/-- The Weyl expectation
`A_{u,v} = ∑ x, conj (ψ (x+u)) * ω^{v·x} * ψ x`. -/
noncomputable def A (ψ : Idx → ℂ) (u v : Idx) : ℂ :=
  ∑ x, (starRingEnd ℂ) (ψ (x + u)) * omega ^ (dot v x) * ψ x

/-- Stabilizer purity `P(ψ) = (1/25) ∑_{u,v} |A_{u,v}|⁴`. -/
noncomputable def P (ψ : Idx → ℂ) : ℝ :=
  (1 / 25) * ∑ u, ∑ v, ‖A ψ u v‖ ^ 4

theorem omega_norm : ‖omega‖ = 1 := by
  unfold omega
  exact Complex.norm_exp_ofReal_mul_I _

/-- The `u = v = 0` Weyl expectation of a normalized state is `1`. -/
theorem A_zero_zero {ψ : Idx → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    A ψ 0 0 = 1 := by
  unfold A
  have hterm : ∀ x : Idx,
      (starRingEnd ℂ) (ψ (x + 0)) * omega ^ (dot 0 x) * ψ x
        = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp [dot, Complex.conj_mul']
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Complex.ofReal_sum, hψ]
  simp

/-- Weak general bound: `P(ψ) ≥ 1/25` for normalized `ψ`.
The brief asks for `49/625`; this is strictly weaker. -/
theorem P_ge_one_div_25 {ψ : Idx → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    1 / 25 ≤ P ψ := by
  have hnonneg : ∀ u v : Idx, 0 ≤ ‖A ψ u v‖ ^ 4 :=
    fun u v => pow_nonneg (norm_nonneg _) _
  have hinner : ‖A ψ 0 0‖ ^ 4 ≤ ∑ v, ‖A ψ 0 v‖ ^ 4 :=
    Finset.single_le_sum (fun v _ => hnonneg 0 v) (Finset.mem_univ 0)
  have houter : (∑ v, ‖A ψ 0 v‖ ^ 4) ≤ ∑ u, ∑ v, ‖A ψ u v‖ ^ 4 :=
    Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg (fun v _ => hnonneg u v))
      (Finset.mem_univ 0)
  rw [A_zero_zero hψ] at hinner
  simp at hinner
  unfold P
  linarith [hinner.trans houter]

/-- Hence the order-two stabilizer Rényi entropy is at most
`log 25` (weaker than the brief's `log (625/49)`). -/
theorem neg_log_P_le_log_25 {ψ : Idx → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    -Real.log (P ψ) ≤ Real.log 25 := by
  have hP := P_ge_one_div_25 hψ
  have hlog : Real.log (1 / 25 : ℝ) ≤ Real.log (P ψ) :=
    Real.log_le_log (by norm_num) hP
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog
  linarith

/-- Computational basis state `δ_a`. -/
def basisState (a : Idx) : Idx → ℂ :=
  fun x => if x = a then 1 else 0

theorem basisState_normalized (a : Idx) :
    ∑ x, ‖basisState a x‖ ^ 2 = 1 := by
  unfold basisState
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Weyl expectations of a basis state: a phase when `u = 0`,
and `0` otherwise. -/
theorem A_basisState (a u v : Idx) :
    A (basisState a) u v = if u = 0 then omega ^ (dot v a) else 0 := by
  unfold A basisState
  by_cases hu : u = 0
  · subst hu
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = a
    · simp [hx, hu]
    · simp [hx]

/-- A computational basis state has stabilizer purity exactly `1`. -/
theorem P_basisState (a : Idx) : P (basisState a) = 1 := by
  unfold P
  have hterm : ∀ u v : Idx, ‖A (basisState a) u v‖ ^ 4
      = if u = 0 then 1 else 0 := by
    intro u v
    rw [A_basisState]
    by_cases hu : u = 0
    · rw [if_pos hu, if_pos hu, norm_pow, omega_norm]
      norm_num
    · rw [if_neg hu, if_neg hu]
      simp
  rw [Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun v _ => hterm u v))]
  rw [Finset.sum_eq_single 0]
  · simp [Finset.sum_const, Finset.card_univ]
  · intro u _ hu
    simp [hu]
  · simp

/-- Hence a computational basis state has stabilizer Rényi
entropy `0`. -/
theorem neg_log_P_basisState (a : Idx) :
    -Real.log (P (basisState a)) = 0 := by
  rw [P_basisState]
  simp

end TwoQuquintStabilizerEntropy
