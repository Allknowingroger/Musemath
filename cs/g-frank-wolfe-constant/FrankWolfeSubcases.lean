import Mathlib.Tactic

/-!
# g-frank-wolfe-constant — subcases (explicitly non-progress)

Stated problem (title): best leading constant for projection-free
smooth convex optimisation.  Catalogue known: `1/4 ≤ c ≤ 1`
(classical Frank–Wolfe gives `2`); in a general norm the best upper
constant is `1.91`.  Own explicit definitions below; not claimed as
a proof of the posed target.  No improved leading constant, lower
bound family, or exact constant is formalised; only elementary
shadows: the standard step size `2/(t+2)` lies in `(0,1]`, the
one-step recurrence from smoothness and the linear oracle, the
classical `O(1/t)` bound that recurrence implies, duality-gap
optimality criteria, and arithmetic of the known constants.

Genuine attempt (side probe, fw125_search.py, not formalised):
Frank–Wolfe with step `2/(t+2)` on random diagonal quadratics
(`L = 1`) over simplices and boxes, and on a segment.  Worst ratios
`h_t (t+2) / D^2` over 200 trials stayed below `0.73` on simplices
(`n = 2..20`) and below `0.43` on boxes at the sampled times, and
the segment example `f = x^2/2` on `[0,1]` attains ratio `1` at
`t = 0`.  No improved constant and no lower-bound family found.
-/

namespace FrankWolfeSubcases

/-- Standard Frank–Wolfe step size. -/
noncomputable def step (t : ℕ) : ℝ := 2 / (t + 2)

theorem step_pos (t : ℕ) : 0 < step t := by
  unfold step; positivity

theorem step_le_one (t : ℕ) : step t ≤ 1 := by
  unfold step
  rw [div_le_one (by positivity : (0:ℝ) < t + 2)]
  have : (0:ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
  linarith

theorem step_zero : step 0 = 1 := by norm_num [step]

theorem one_sub_step (t : ℕ) :
    1 - step t = (t : ℝ) / (t + 2) := by
  unfold step
  field_simp
  ring

/-- One-step recurrence shadow: smoothness plus the linear oracle give
`h' ≤ (1-γ) h + (L D^2 / 2) γ^2`, assuming the two ingredient
inequalities (descent lemma and gap at least `h`). -/
theorem recurrence_of_descent {h h' gap γ L D : ℝ}
    (hγ : 0 ≤ γ) (hgap : h ≤ gap)
    (hdesc : h' ≤ h - γ * gap + (L * D ^ 2 / 2) * γ ^ 2) :
    h' ≤ (1 - γ) * h + (L * D ^ 2 / 2) * γ ^ 2 := by
  have : γ * h ≤ γ * gap := by exact mul_le_mul_of_nonneg_left hgap hγ
  linarith

/-- Duality gap zero certifies optimality, in the abstract form
`f* ≥ f - gap`. -/
theorem optimal_of_gap_eq_zero {f fstar gap : ℝ}
    (h : fstar ≥ f - gap) (hg : gap = 0) : f ≤ fstar := by linarith

theorem gap_nonneg_of_le {f fstar gap : ℝ}
    (h : fstar ≥ f - gap) (hle : fstar ≤ f) : 0 ≤ gap := by linarith

/-- Classical bound from the recurrence: if `h 0 ≤ L * D^2` and each
step satisfies the recurrence with `γ = 2/(t+2)`, then
`h t ≤ 2 * L * D^2 / (t + 2)`.  This is the classical constant `2`
in this normalisation, not an improvement. -/
theorem classical_bound {h : ℕ → ℝ} {L D : ℝ}
    (hLD : 0 ≤ L * D ^ 2) (h0 : h 0 ≤ L * D ^ 2)
    (hrec : ∀ t, h (t + 1) ≤ (1 - step t) * h t
      + (L * D ^ 2 / 2) * (step t) ^ 2) :
    ∀ t, h t ≤ 2 * (L * D ^ 2) / (t + 2) := by
  intro t
  induction t with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have : 2 * (L * D ^ 2) / 2 = L * D ^ 2 := by ring
    rw [this]; exact h0
  | succ t ih =>
    have ht : (0:ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
    have hstep : step t = 2 / (t + 2) := rfl
    have hcoef : 0 ≤ 1 - step t := by
      rw [one_sub_step]; positivity
    have h1 : h (t + 1) ≤ (1 - step t) * (2 * (L * D ^ 2) / (t + 2))
        + (L * D ^ 2 / 2) * (step t) ^ 2 :=
      le_trans (hrec t) (by
        have := mul_le_mul_of_nonneg_left ih hcoef
        linarith)
    refine le_trans h1 ?_
    rw [hstep]
    push_cast
    have h2 : (0:ℝ) < (t : ℝ) + 2 := by linarith
    have h3 : (0:ℝ) < (t : ℝ) + 1 + 2 := by linarith
    rw [le_div_iff₀ h3]
    field_simp
    nlinarith [hLD, ht, sq_nonneg ((t : ℝ) + 2)]

/-- The bound tends to zero at rate `1/t`: for any `ε > 0` there is a
time after which the classical bound is below `ε` (when `L D^2 > 0`
the required time is explicit). -/
theorem bound_lt_of_large {L D ε : ℝ} (hε : 0 < ε)
    (t : ℕ) (ht : 2 * (L * D ^ 2) / ε < t + 2) :
    2 * (L * D ^ 2) / (t + 2) < ε := by
  have ht' : (0:ℝ) < t + 2 := by positivity
  rw [div_lt_iff₀ ht']
  rw [div_lt_iff₀ hε] at ht
  linarith [ht]

/-- Segment example: `f = x^2/2` on `[0,1]` at `x = 1` has
suboptimality `1/2`, ratio `h * (0+2) / D^2 = 1` with `D = 1`. -/
theorem segment_example : (1:ℝ) ^ 2 / 2 * (0 + 2) / 1 ^ 2 = 1 := by
  norm_num

/-- Arithmetic of the catalogue constants `1/4 ≤ c ≤ 1`, classical
`2`, general-norm upper `1.91`. -/
theorem constants_le : (1:ℝ) / 4 ≤ 1 ∧ (1:ℝ) ≤ 191 / 100
    ∧ (191:ℝ) / 100 ≤ 2 := by norm_num

theorem constants_gap : (1:ℝ) - 1 / 4 = 3 / 4 ∧ (2:ℝ) - 1 = 1 := by
  norm_num

/-- Convex combination shadow: the FW update stays in any convex set
containing the current point and the oracle vertex (abstract form). -/
theorem update_mem {C : Set ℝ} (hC : Convex ℝ C) {x s : ℝ}
    (hx : x ∈ C) (hs : s ∈ C) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - γ) * x + γ * s ∈ C :=
  hC hx hs (by linarith) hγ0 (by ring)

theorem main_subcase {h : ℕ → ℝ} {L D : ℝ}
    (hLD : 0 ≤ L * D ^ 2) (h0 : h 0 ≤ L * D ^ 2)
    (hrec : ∀ t, h (t + 1) ≤ (1 - step t) * h t
      + (L * D ^ 2 / 2) * (step t) ^ 2) :
    (∀ t, 0 < step t ∧ step t ≤ 1)
      ∧ (∀ t, h t ≤ 2 * (L * D ^ 2) / (t + 2))
      ∧ (1:ℝ) / 4 ≤ 1 ∧ (1:ℝ) ≤ 2 := by
  refine ⟨fun t => ⟨step_pos t, step_le_one t⟩,
    classical_bound hLD h0 hrec, by norm_num, by norm_num⟩

#print axioms step_pos
#print axioms step_le_one
#print axioms recurrence_of_descent
#print axioms optimal_of_gap_eq_zero
#print axioms classical_bound
#print axioms bound_lt_of_large
#print axioms segment_example
#print axioms constants_le
#print axioms update_mem
#print axioms main_subcase

end FrankWolfeSubcases
