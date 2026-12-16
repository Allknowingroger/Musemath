import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Glucose–insulin SDM: exact equilibrium and loop-gain algebra

Iteration 42 exact subcase for
`glucose-insulin-sdm-global-stability`.  Explicitly non-progress:
nothing here proves global (or local) asymptotic stability of the
delay system at the fitted parameters of subjects 7 and 27, or at any
parameters, and no periodic orbit is exhibited.  What is proved,
sorry-free, for the model
`G' = b - e*G - a*G*I`, `I' = d * f (G (t - τ)) - c * I` with Hill
function `f x = x^γ / (α^γ + x^γ)` (all parameters positive, `γ > 0`
here; the brief has `γ > 1`) is

* `0 < f x < 1` for `x > 0`, `f α = 1 / 2`,
  `1 - f x = 1 / (1 + (x / α)^γ)`, and `f` is strictly increasing
  on positive inputs;
* `f` is differentiable at `x > 0` with
  `f' x = γ * f x * (1 - f x) / x`;
* there is a unique positive equilibrium `(G, I)`, i.e. a unique
  pair `G > 0`, `I > 0` with `b = e * G + a * G * I` and
  `c * I = d * f G`; every positive equilibrium satisfies
  `b / (e + a * d / c) < G < b / e` and `I < d / c`;
* the loop-gain identity `a * G * d * f' G = γ * a * c * I * (1 - f G)`
  at equilibrium, so the Palumbo–Panunzi–De Gaetano sufficient
  condition `γ * a * I * (1 - f G) ≤ e + a * I` (the brief's
  `γ * a * I / (1 + (G / α)^γ) ≤ e + a * I`) is equivalent to
  `a * G * d * f' G ≤ c * (e + a * I)`: the linearised loop gain
  `a * G * d * f' G / c` does not exceed the glucose clearance rate
  `e + a * I`.

No delay dynamics, characteristic equation, Hopf analysis, or
stability conclusion is claimed.
-/

namespace GlucoseInsulin42

open Real Set

/-- The Hill function `f x = x^γ / (α^γ + x^γ)` of the SDM. -/
noncomputable def hill (α γ x : ℝ) : ℝ := x ^ γ / (α ^ γ + x ^ γ)

theorem hill_pos {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < hill α γ x := by
  unfold hill
  positivity

theorem hill_lt_one {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    hill α γ x < 1 := by
  unfold hill
  rw [div_lt_one (by positivity : (0:ℝ) < α ^ γ + x ^ γ)]
  have : (0:ℝ) < α ^ γ := by positivity
  linarith

theorem hill_self {α γ : ℝ} (hα : 0 < α) : hill α γ α = 1 / 2 := by
  unfold hill
  have h : (0:ℝ) < α ^ γ := by positivity
  field_simp
  ring

theorem one_sub_hill {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    1 - hill α γ x = 1 / (1 + (x / α) ^ γ) := by
  unfold hill
  rw [Real.div_rpow hx.le hα.le]
  have hA : (0:ℝ) < α ^ γ := by positivity
  have hX : (0:ℝ) < x ^ γ := by positivity
  field_simp
  ring

theorem hill_strictMonoOn {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    StrictMonoOn (hill α γ) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  have hA : (0:ℝ) < α ^ γ := by positivity
  have hX : (0:ℝ) < x ^ γ := by positivity
  have hY : (0:ℝ) < y ^ γ := by positivity
  have hXY : x ^ γ < y ^ γ := Real.rpow_lt_rpow hx.le hxy hγ
  unfold hill
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hXY hA]

/-- Derivative of the Hill function at a positive point, in the
log-slope form `γ * f x * (1 - f x) / x`. -/
theorem hasDerivAt_hill {α γ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (hill α γ) (γ * hill α γ x * (1 - hill α γ x) / x) x := by
  have hA : (0:ℝ) < α ^ γ := by positivity
  have hX : (0:ℝ) < x ^ γ := by positivity
  have hden : α ^ γ + x ^ γ ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => t ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden' : HasDerivAt (fun t : ℝ => α ^ γ + t ^ γ) (γ * x ^ (γ - 1)) x := by
    simpa using hnum.const_add (α ^ γ)
  have hquot := hnum.div hden' hden
  have hval : (γ * x ^ (γ - 1) * (α ^ γ + x ^ γ) - x ^ γ * (γ * x ^ (γ - 1)))
        / (α ^ γ + x ^ γ) ^ 2
      = γ * hill α γ x * (1 - hill α γ x) / x := by
    have hpow : x ^ (γ - 1) * x = x ^ γ := by
      rw [← Real.rpow_add_one hx.ne' (γ - 1)]
      ring_nf
    unfold hill
    field_simp
    linear_combination γ * α ^ γ * hpow
  rw [hval] at hquot
  exact hquot

/-- A positive equilibrium is unique: two pairs `G > 0`, `I > 0`
satisfying the equilibrium equations coincide. -/
theorem equilibrium_unique {a b c d e α γ G₁ I₁ G₂ I₂ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ)
    (hG₁ : 0 < G₁) (_hI₁ : 0 < I₁) (hG₂ : 0 < G₂) (_hI₂ : 0 < I₂)
    (h1 : b = e * G₁ + a * G₁ * I₁) (h2 : c * I₁ = d * hill α γ G₁)
    (h3 : b = e * G₂ + a * G₂ * I₂) (h4 : c * I₂ = d * hill α γ G₂) :
    G₁ = G₂ ∧ I₁ = I₂ := by
  have key : ∀ G I : ℝ, 0 < G → c * I = d * hill α γ G →
      a * G * I = (a * d / c) * (G * hill α γ G) := by
    intro G I _ hI
    field_simp
    linarith [hI]
  have hmono : ∀ x y : ℝ, 0 < x → x < y →
      e * x + (a * d / c) * (x * hill α γ x)
        < e * y + (a * d / c) * (y * hill α γ y) := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans hxy
    have hf : hill α γ x < hill α γ y :=
      hill_strictMonoOn hα hγ hx hy hxy
    have hfx : 0 < hill α γ x := hill_pos hα hx
    have hprod : x * hill α γ x < y * hill α γ y :=
      calc x * hill α γ x < y * hill α γ x :=
            mul_lt_mul_of_pos_right hxy hfx
        _ < y * hill α γ y := mul_lt_mul_of_pos_left hf hy
    have hcoef : 0 < a * d / c := by positivity
    have := mul_lt_mul_of_pos_left hprod hcoef
    have := mul_lt_mul_of_pos_left hxy he
    linarith
  have hG : G₁ = G₂ := by
    rcases lt_trichotomy G₁ G₂ with h | h | h
    · have := hmono G₁ G₂ hG₁ h
      rw [key G₁ I₁ hG₁ h2] at h1
      rw [key G₂ I₂ hG₂ h4] at h3
      linarith
    · exact h
    · have := hmono G₂ G₁ hG₂ h
      rw [key G₁ I₁ hG₁ h2] at h1
      rw [key G₂ I₂ hG₂ h4] at h3
      linarith
  refine ⟨hG, ?_⟩
  have : c * I₁ = c * I₂ := by rw [h2, h4, hG]
  exact mul_left_cancel₀ hc.ne' this

/-- Bounds satisfied by every positive equilibrium. -/
theorem equilibrium_bounds {a b c d e α γ G I : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α)
    (hG : 0 < G) (hI : 0 < I)
    (h1 : b = e * G + a * G * I) (h2 : c * I = d * hill α γ G) :
    b / (e + a * d / c) < G ∧ G < b / e ∧ I < d / c := by
  have hf1 : hill α γ G < 1 := hill_lt_one hα hG
  have hf0 : 0 < hill α γ G := hill_pos hα hG
  have hIlt : I < d / c := by
    rw [lt_div_iff₀ hc]
    have : d * hill α γ G < d := by
      have := mul_lt_mul_of_pos_left hf1 hd
      simpa using this
    linarith
  refine ⟨?_, ?_, hIlt⟩
  · have hcoef : 0 < e + a * d / c := by positivity
    rw [div_lt_iff₀ hcoef]
    have hlt : a * G * I < a * G * (d / c) := by
      apply mul_lt_mul_of_pos_left hIlt
      positivity
    have : b < G * (e + a * d / c) := by
      rw [h1]
      have heq : G * (e + a * d / c) = e * G + a * G * (d / c) := by ring
      rw [heq]
      linarith
    linarith
  · rw [lt_div_iff₀ he]
    have hpos : 0 < a * G * I := by positivity
    linarith

/-- Existence of a positive equilibrium, by the intermediate value
theorem applied to `G ↦ e * G + a * G * (d / c) * f G`. -/
theorem equilibrium_exists {a b c d e α γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) :
    ∃ G I : ℝ, 0 < G ∧ 0 < I ∧ b = e * G + a * G * I
      ∧ c * I = d * hill α γ G := by
  set φ : ℝ → ℝ := fun G => e * G + a * G * (d / c) * hill α γ G with hφ
  have hcont : ContinuousOn φ (Icc 0 (b / e + 1)) := by
    apply ContinuousOn.add
    · exact continuousOn_const.mul continuousOn_id
    · apply ContinuousOn.mul
      · exact (continuousOn_const.mul continuousOn_id).mul continuousOn_const
      · unfold hill
        apply ContinuousOn.div
        · exact (Real.continuous_rpow_const hγ.le).continuousOn
        · exact continuousOn_const.add
            (Real.continuous_rpow_const hγ.le).continuousOn
        · intro G hG
          simp only [mem_Icc] at hG
          have hA : (0:ℝ) < α ^ γ := by positivity
          have hGγ : (0:ℝ) ≤ G ^ γ := Real.rpow_nonneg hG.1 γ
          positivity
  have htop : 0 ≤ b / e + 1 := by positivity
  have hφ0 : φ 0 = 0 := by
    simp [hφ, hill, Real.zero_rpow hγ.ne']
  have hφtop : b ≤ φ (b / e + 1) := by
    have hG : 0 < b / e + 1 := by positivity
    have hf : 0 < hill α γ (b / e + 1) := hill_pos hα hG
    have hpos : 0 < a * (b / e + 1) * (d / c) * hill α γ (b / e + 1) := by
      positivity
    have heq : e * (b / e + 1) = b + e := by field_simp
    simp only [hφ]
    linarith
  obtain ⟨G, hGmem, hGeq⟩ :=
    intermediate_value_Icc htop hcont (a := 0) (b := b / e + 1) (f := φ)
      ⟨by rw [hφ0]; exact hb.le, hφtop⟩
  simp only [mem_Icc] at hGmem
  have hG : 0 < G := by
    rcases hGmem.1.eq_or_lt with h | h
    · exfalso
      rw [← h, hφ0] at hGeq
      exact hb.ne' hGeq.symm
    · exact h
  refine ⟨G, (d / c) * hill α γ G, hG,
    mul_pos (by positivity) (hill_pos hα hG), ?_, by field_simp⟩
  have hφG : φ G = b := hGeq
  simp only [hφ] at hφG
  rw [← hφG]
  ring

/-- Loop-gain identity at equilibrium: with `f' G` the derivative
value `γ * f G * (1 - f G) / G`,
`a * G * d * f' G = γ * a * c * I * (1 - f G)`. -/
theorem loop_gain_identity {a c d α γ G I : ℝ}
    (hG : 0 < G) (h2 : c * I = d * hill α γ G) :
    a * G * d * (γ * hill α γ G * (1 - hill α γ G) / G)
      = γ * a * c * I * (1 - hill α γ G) := by
  field_simp
  linear_combination (-(a * γ * (1 - hill α γ G))) * h2

/-- The Palumbo–Panunzi–De Gaetano condition
`γ * a * I * (1 - f G) ≤ e + a * I` is equivalent to the loop-gain
bound `a * G * d * f' G ≤ c * (e + a * I)`. -/
theorem palumbo_condition_iff {a c d e α γ G I : ℝ}
    (hc : 0 < c) (hG : 0 < G) (h2 : c * I = d * hill α γ G) :
    γ * a * I * (1 - hill α γ G) ≤ e + a * I
      ↔ a * G * d * (γ * hill α γ G * (1 - hill α γ G) / G)
        ≤ c * (e + a * I) := by
  rw [loop_gain_identity hG h2]
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hc.le
    calc γ * a * c * I * (1 - hill α γ G)
        = c * (γ * a * I * (1 - hill α γ G)) := by ring
      _ ≤ c * (e + a * I) := this
  · intro h
    have h' : c * (γ * a * I * (1 - hill α γ G)) ≤ c * (e + a * I) := by
      calc c * (γ * a * I * (1 - hill α γ G))
          = γ * a * c * I * (1 - hill α γ G) := by ring
        _ ≤ c * (e + a * I) := h
    exact le_of_mul_le_mul_left h' hc

end GlucoseInsulin42

#print axioms GlucoseInsulin42.hill_pos
#print axioms GlucoseInsulin42.hill_lt_one
#print axioms GlucoseInsulin42.hill_self
#print axioms GlucoseInsulin42.one_sub_hill
#print axioms GlucoseInsulin42.hill_strictMonoOn
#print axioms GlucoseInsulin42.hasDerivAt_hill
#print axioms GlucoseInsulin42.equilibrium_unique
#print axioms GlucoseInsulin42.equilibrium_bounds
#print axioms GlucoseInsulin42.equilibrium_exists
#print axioms GlucoseInsulin42.loop_gain_identity
#print axioms GlucoseInsulin42.palumbo_condition_iff
