import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# santa-claus-config-lp-gap — non-progress subcases (entry 556)

Own explicit definitions.  The posed question — the integrality
gap of the configuration LP for restricted Santa Claus, catalogue
known between `2` and `13 / 4` — is untouched; no improved upper
bound and no gap example is given here.

Proved shadows: bundle values of an allocation are nonnegative,
their sum is at most the total item size, so a common lower bound
`T` on every bundle forces `m * T ≤ total`; some agent is at most
the average; scaling and pointwise monotonicity of bundle values;
the same averaging bound for a fractional configuration solution
(agent weights summing to one, item capacities at most one, every
used configuration worth at least `T`), which is the LP-side
shadow; and the catalogue window arithmetic.
-/

namespace SantaClausSubcases

open Finset

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

/-- Value of the bundle assigned to agent `a`. -/
def bundle (p : I → ℝ) (assign : I → Option A) (a : A) : ℝ :=
  ∑ j, if assign j = some a then p j else 0

/-- Value of a configuration (a set of items). -/
def configValue (p : I → ℝ) (C : Finset I) : ℝ :=
  ∑ j ∈ C, p j

omit [Fintype A] [DecidableEq I] in
theorem bundle_nonneg {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : I → Option A) (a : A) : 0 ≤ bundle p assign a := by
  unfold bundle
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h
  · exact hp j
  · exact le_refl 0

omit [Fintype A] [DecidableEq I] in
theorem bundle_le_total {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : I → Option A) (a : A) :
    bundle p assign a ≤ ∑ j, p j := by
  unfold bundle
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · exact le_refl _
  · exact hp j

omit [DecidableEq I] in
theorem sum_bundle_le_total {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : I → Option A) :
    ∑ a, bundle p assign a ≤ ∑ j, p j := by
  unfold bundle
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  cases h : assign j with
  | none =>
      simp [hp j]
  | some a =>
      have : (∑ b, if (some a : Option A) = some b then p j else 0) = p j := by
        simp
      rw [this]

omit [DecidableEq I] in
theorem card_mul_le_total_of_forall_le {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : I → Option A) {T : ℝ}
    (hT : ∀ a, T ≤ bundle p assign a) :
    (Fintype.card A : ℝ) * T ≤ ∑ j, p j := by
  have h1 : (Fintype.card A : ℝ) * T ≤ ∑ a, bundle p assign a := by
    have hconst : (Fintype.card A : ℝ) * T = ∑ _a : A, T := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun a _ => hT a
  exact le_trans h1 (sum_bundle_le_total hp assign)

omit [DecidableEq I] in
theorem exists_bundle_le_average {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : I → Option A) [Nonempty A] :
    ∃ a, bundle p assign a ≤ (∑ j, p j) / Fintype.card A := by
  by_contra h
  push Not at h
  have hcard : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos
  have h1 : (∑ j, p j) < ∑ a, bundle p assign a := by
    have h2 : ∑ _a : A, (∑ j, p j) / Fintype.card A
        < ∑ a, bundle p assign a :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun a _ => h a
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hcard)] at h2
  exact not_lt_of_ge (sum_bundle_le_total hp assign) h1

omit [Fintype A] [DecidableEq I] in
theorem bundle_smul (c : ℝ) (p : I → ℝ) (assign : I → Option A) (a : A) :
    bundle (fun j => c * p j) assign a = c * bundle p assign a := by
  unfold bundle
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

omit [Fintype A] [DecidableEq I] in
theorem bundle_mono {p q : I → ℝ} (h : ∀ j, p j ≤ q j)
    (assign : I → Option A) (a : A) :
    bundle p assign a ≤ bundle q assign a := by
  unfold bundle
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · exact h j
  · exact le_refl 0

omit [Fintype A] [DecidableEq I] in
theorem bundle_eq_sum_eligible {p : I → ℝ} (assign : I → Option A)
    (elig : I → A → Prop) [DecidableRel elig]
    (hresp : ∀ j a, assign j = some a → elig j a) (a : A) :
    bundle p assign a
      = ∑ j ∈ Finset.univ.filter (fun j => elig j a),
          if assign j = some a then p j else 0 := by
  unfold bundle
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hnelig : ¬ elig j a := by
    intro he
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩)
  split_ifs with h
  · exact absurd (hresp j a h) hnelig
  · rfl

omit [DecidableEq A] in
/-- LP-side shadow: a fractional configuration solution with every
used configuration worth at least `T` still forces `m * T ≤ total`,
by averaging over agents and item capacities. -/
theorem lp_card_mul_le_total {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (x : A → Finset I → ℝ) {T : ℝ}
    (hx : ∀ a C, 0 ≤ x a C)
    (hagent : ∀ a, ∑ C, x a C = 1)
    (hitem : ∀ j, ∑ a, ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C ≤ 1)
    (hconfig : ∀ a C, x a C ≠ 0 → T ≤ configValue p C) :
    (Fintype.card A : ℝ) * T ≤ ∑ j, p j := by
  have expand : ∀ a, ∑ C, x a C * configValue p C
      = ∑ j, p j * ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C := by
    intro a
    calc ∑ C, x a C * configValue p C
        = ∑ C, ∑ j ∈ C, x a C * p j := by
          apply Finset.sum_congr rfl
          intro C _
          unfold configValue
          rw [Finset.mul_sum]
      _ = ∑ C, ∑ j, if j ∈ C then x a C * p j else 0 := by
          apply Finset.sum_congr rfl
          intro C _
          rw [← Finset.sum_filter]
          simp
      _ = ∑ j, ∑ C, if j ∈ C then x a C * p j else 0 := Finset.sum_comm
      _ = ∑ j, p j * ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro C _
          split_ifs with hj
          · ring
          · simp
  have key : ∀ a, T ≤ ∑ j, p j
      * ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C := by
    intro a
    have h1 : T = ∑ C, x a C * T := by
      rw [← Finset.sum_mul, hagent a, one_mul]
    rw [h1, ← expand a]
    apply Finset.sum_le_sum
    intro C _
    by_cases hC : x a C = 0
    · simp [hC]
    · exact mul_le_mul_of_nonneg_left (hconfig a C hC) (hx a C)
  have hsum : (Fintype.card A : ℝ) * T
      ≤ ∑ a, ∑ j, p j * ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C := by
    have hconst : (Fintype.card A : ℝ) * T = ∑ _a : A, T := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun a _ => key a
  refine le_trans hsum ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum]
  calc p j * ∑ a, ∑ C ∈ Finset.univ.filter (fun C => j ∈ C), x a C
      ≤ p j * 1 := mul_le_mul_of_nonneg_left (hitem j) (hp j)
    _ = p j := mul_one _

theorem constants_window : (2 : ℝ) < 13 / 4 ∧ (13 : ℝ) / 4 - 2 = 5 / 4 := by
  norm_num

theorem gap_le_of_mem {g : ℝ} (h1 : 2 ≤ g) (h2 : g ≤ 13 / 4) :
    g - 2 ≤ 5 / 4 ∧ 0 ≤ g - 2 := by
  constructor <;> linarith

theorem main_subcase : (2 : ℝ) < 13 / 4 := by norm_num

#print axioms bundle_nonneg
#print axioms bundle_le_total
#print axioms sum_bundle_le_total
#print axioms card_mul_le_total_of_forall_le
#print axioms exists_bundle_le_average
#print axioms bundle_smul
#print axioms bundle_mono
#print axioms bundle_eq_sum_eligible
#print axioms lp_card_mul_le_total
#print axioms constants_window
#print axioms gap_le_of_mem
#print axioms main_subcase

end SantaClausSubcases
