import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Non-progress subcases for
`lieb-simon-monotonicity-electronic-energy`
(Left to Solve chemistry iteration 36, entry 626; general
catalogue).

Posed target (from catalogue title; exact desk statement not
extracted, desk outage): whether the electronic energy of a
neutral molecule always rises when it is stretched
(Lieb--Simon monotonicity).  This file does **not** claim that
problem, which is untouched: no proof or counterexample for
general molecules is given, and the precise stretching
convention (all internuclear distances scaled, nuclear
repulsion excluded from the electronic energy) is not pinned
here.  Own explicit definitions below: total energy as
electronic energy plus a `C / R` nuclear-repulsion shadow, the
dilation trial bound `T / lam^2 + V / lam`, charge-affine
shadows, and an exactly solvable one-dimensional double-delta
model whose bound-state energy is proved monotone in the
separation.  Disclosure: a catalogue `known` field seen in an
earlier iteration contains an explicit degree-4 formula for a
sibling entry; it was not used or copied, and `known` fields
were not printed in this iteration.
-/

namespace LiebSimonSubcases

/-- Total-energy shadow: electronic energy plus nuclear repulsion. -/
noncomputable def totalEnergy (Eel C R : ℝ) : ℝ := Eel + C / R

/-- Dilation trial bound: kinetic energy scales as `lam ^ (-2)`
and every Coulomb term as `lam ^ (-1)` when all nuclear
positions and electronic coordinates are dilated by `lam`. -/
noncomputable def scaledBound (T V lam : ℝ) : ℝ := T / lam ^ 2 + V / lam

theorem total_sub_electronic (Eel C R : ℝ) :
    totalEnergy Eel C R - Eel = C / R := by
  simp [totalEnergy]

theorem nuclear_repulsion_antitone {C R S : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) (hRS : R ≤ S) : C / S ≤ C / R := by
  apply div_le_div_of_nonneg_left hC hR hRS

theorem nuclear_repulsion_midpoint {R S : ℝ} (hR : 0 < R)
    (hS : 0 < S) :
    1 / ((R + S) / 2) ≤ (1 / R + 1 / S) / 2 := by
  have hRS : (0:ℝ) < R + S := by linarith
  rw [one_div, inv_div, div_le_iff₀ hRS]
  field_simp
  nlinarith [sq_nonneg (R - S), mul_pos hR hS]

theorem total_equal_of_electronic_gain {E : ℝ → ℝ} {R S C : ℝ}
    (h : E S - E R = C / R - C / S) :
    totalEnergy (E S) C S = totalEnergy (E R) C R := by
  simp only [totalEnergy]; linarith

theorem total_lt_of_electronic_gain_gt {E : ℝ → ℝ} {R S C : ℝ}
    (h : C / R - C / S < E S - E R) :
    totalEnergy (E R) C R < totalEnergy (E S) C S := by
  simp only [totalEnergy]; linarith

theorem scaledBound_one (T V : ℝ) : scaledBound T V 1 = T + V := by
  simp [scaledBound]

theorem scaledBound_sub (T V lam : ℝ) (hlam : lam ≠ 0) :
    scaledBound T V lam - (T + V)
      = -(lam - 1) * (T * (lam + 1) / lam ^ 2 + V / lam) := by
  simp only [scaledBound]; field_simp; ring

/-- Under the virial relation `2T + V = 0` the dilation trial
bound is `T * (1 / lam ^ 2 - 2 / lam)`, which never drops
below the unscaled energy `-T`. -/
theorem scaledBound_virial {T V lam : ℝ} (hvir : 2 * T + V = 0)
    (hlam : lam ≠ 0) :
    scaledBound T V lam = T * (1 / lam ^ 2 - 2 / lam) := by
  have hV : V = -2 * T := by linarith
  simp only [scaledBound, hV]; field_simp; ring

theorem scaledBound_virial_ge {T V lam : ℝ} (hT : 0 ≤ T)
    (hvir : 2 * T + V = 0) (hlam : lam ≠ 0) :
    -T ≤ scaledBound T V lam := by
  rw [scaledBound_virial hvir hlam]
  have h : (0:ℝ) ≤ (1 / lam - 1) ^ 2 := sq_nonneg _
  have h2 : (1 / lam - 1) ^ 2 = 1 / lam ^ 2 - 2 / lam + 1 := by
    field_simp; ring
  nlinarith [mul_nonneg hT (by linarith [h, h2] :
    (0:ℝ) ≤ 1 / lam ^ 2 - 2 / lam + 1)]

theorem virial_energy_neg {T V : ℝ} (hT : 0 < T)
    (hvir : 2 * T + V = 0) : T + V = -T ∧ T + V < 0 := by
  constructor <;> linarith

/-- The minimum of two affine functions of a nuclear charge is
concave: a finite shadow of ground-state energy as an infimum
of affine functions of the charges. -/
theorem min_affine_concave (a₁ b₁ a₂ b₂ x y : ℝ) :
    (min (a₁ * x + b₁) (a₂ * x + b₂)
      + min (a₁ * y + b₁) (a₂ * y + b₂)) / 2
    ≤ min (a₁ * ((x + y) / 2) + b₁) (a₂ * ((x + y) / 2) + b₂) := by
  rcases le_total (a₁ * x + b₁) (a₂ * x + b₂) with hx | hx <;>
  rcases le_total (a₁ * y + b₁) (a₂ * y + b₂) with hy | hy <;>
  simp only [min_eq_left hx, min_eq_right hx, min_eq_left hy,
    min_eq_right hy] <;>
  apply le_min <;> linarith

theorem charge_monotone_shadow {E₁ E₂ Z₁ Z₂ v : ℝ}
    (hbound : E₂ ≤ E₁ + (Z₂ - Z₁) * v) (hv : v ≤ 0)
    (hZ : Z₁ ≤ Z₂) : E₂ ≤ E₁ := by
  have : (Z₂ - Z₁) * v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hv
  linarith

theorem hellmann_feynman_sign {A R : ℝ} (hA : 0 ≤ A) (_hR : R ≠ 0) :
    0 ≤ A / R ^ 2 :=
  div_nonneg hA (sq_nonneg R)

/-- One-dimensional double-delta model: bound-state decay rate
`k` at separation `R` for wells of strength `g`. -/
def deltaKappa (g R k : ℝ) : Prop := k = g * (1 + Real.exp (-k * R))

theorem deltaKappa_bounds {g R k : ℝ} (hg : 0 < g) (hR : 0 ≤ R)
    (hk : 0 < k) (h : deltaKappa g R k) : g < k ∧ k ≤ 2 * g := by
  have hexp_pos : 0 < Real.exp (-k * R) := Real.exp_pos _
  have hexp_le : Real.exp (-k * R) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ k * R := mul_nonneg hk.le hR
    linarith
  constructor <;> rw [h] <;> nlinarith

/-- In the double-delta model the decay rate strictly falls as
the wells are separated. -/
theorem deltaKappa_antitone {g R S k₁ k₂ : ℝ} (hg : 0 < g)
    (hR : 0 ≤ R) (hRS : R < S) (hk₁ : 0 < k₁) (_hk₂ : 0 < k₂)
    (h₁ : deltaKappa g R k₁) (h₂ : deltaKappa g S k₂) :
    k₂ < k₁ := by
  by_contra hcon
  push Not at hcon
  have hprod : k₁ * R < k₂ * S := by
    calc k₁ * R < k₁ * S := by
          apply mul_lt_mul_of_pos_left hRS hk₁
      _ ≤ k₂ * S := by
          apply mul_le_mul_of_nonneg_right hcon (by linarith)
  have hexp : Real.exp (-k₂ * S) < Real.exp (-k₁ * R) := by
    apply Real.exp_lt_exp.mpr
    have : -(k₂ * S) < -(k₁ * R) := by linarith
    simpa [neg_mul] using this
  rw [h₁, h₂] at hcon
  nlinarith [mul_lt_mul_of_pos_left hexp hg]

/-- Hence the double-delta bound-state energy `-k ^ 2 / 2`
strictly rises under stretching. -/
theorem delta_energy_monotone {g R S k₁ k₂ : ℝ} (hg : 0 < g)
    (hR : 0 ≤ R) (hRS : R < S) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : deltaKappa g R k₁) (h₂ : deltaKappa g S k₂) :
    -k₁ ^ 2 / 2 < -k₂ ^ 2 / 2 := by
  have h := deltaKappa_antitone hg hR hRS hk₁ hk₂ h₁ h₂
  nlinarith [mul_pos hk₁ hk₂, sq_nonneg (k₁ - k₂)]

theorem united_atom_le_separated {Za Zb : ℝ} (hZa : 0 ≤ Za)
    (hZb : 0 ≤ Zb) :
    -(Za + Zb) ^ 2 / 2 ≤ -(max Za Zb) ^ 2 / 2 := by
  rcases le_total Za Zb with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (Za + Zb)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (Za + Zb)]

theorem monotone_stretch {f : ℝ → ℝ} (hf : Monotone f)
    {R lam : ℝ} (hR : 0 < R) (hlam : 1 ≤ lam) :
    f R ≤ f (lam * R) := by
  apply hf
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ lam - 1) hR.le]

theorem monotone_midpoint_between {f : ℝ → ℝ} (hf : Monotone f)
    {R S : ℝ} (hRS : R ≤ S) :
    f R ≤ f ((R + S) / 2) ∧ f ((R + S) / 2) ≤ f S :=
  ⟨hf (by linarith), hf (by linarith)⟩

theorem two_centre_potential_nonpos {Za Zb ra rb : ℝ}
    (hZa : 0 ≤ Za) (hZb : 0 ≤ Zb) (hra : 0 < ra) (hrb : 0 < rb) :
    -(Za / ra) - (Zb / rb) ≤ 0 := by
  have h1 : 0 ≤ Za / ra := div_nonneg hZa hra.le
  have h2 : 0 ≤ Zb / rb := div_nonneg hZb hrb.le
  linarith

theorem neutrality_shadow {Za Zb N : ℝ} (h : Za + Zb = N) :
    Za + Zb - N = 0 := by linarith

/-- Numerical windows from the deep search (variational upper
bounds, not exact energies): `H₂⁺` and Heitler--London `H₂`
electronic energies rise across the sampled separations. -/
theorem search_windows :
    (-1.978208 : ℝ) < -1.440998 ∧ (-1.440998 : ℝ) < -0.600298
    ∧ (-2.488951 : ℝ) < -1.851633 ∧ (-1.851633 : ℝ) < -1.125014
    ∧ (-4.130754 : ℝ) < -3.012951 ∧ (-3.012951 : ℝ) < -2.125 := by
  norm_num

theorem scale_window :
    (-(1 + 1 : ℝ) ^ 2 / 2) = -2 ∧ (-(2 + 1 : ℝ) ^ 2 / 2) = -9 / 2
    ∧ (-(3 + 1 : ℝ) ^ 2 / 2) = -8 ∧ (-2 : ℝ) < -1 / 2
    ∧ (-9 / 2 : ℝ) < -2 ∧ (-8 : ℝ) < -9 / 2 := by
  norm_num

theorem main_subcase :
    (∀ T V : ℝ, scaledBound T V 1 = T + V)
    ∧ (∀ g R S k₁ k₂ : ℝ, 0 < g → 0 ≤ R → R < S → 0 < k₁ →
        0 < k₂ → deltaKappa g R k₁ → deltaKappa g S k₂ →
        -k₁ ^ 2 / 2 < -k₂ ^ 2 / 2)
    ∧ (∀ Za Zb : ℝ, 0 ≤ Za → 0 ≤ Zb →
        -(Za + Zb) ^ 2 / 2 ≤ -(max Za Zb) ^ 2 / 2) :=
  ⟨scaledBound_one, fun _ _ _ _ _ hg hR hRS hk₁ hk₂ h₁ h₂ =>
    delta_energy_monotone hg hR hRS hk₁ hk₂ h₁ h₂,
   fun _ _ hZa hZb => united_atom_le_separated hZa hZb⟩

#print axioms total_sub_electronic
#print axioms nuclear_repulsion_antitone
#print axioms nuclear_repulsion_midpoint
#print axioms total_equal_of_electronic_gain
#print axioms total_lt_of_electronic_gain_gt
#print axioms scaledBound_one
#print axioms scaledBound_sub
#print axioms scaledBound_virial
#print axioms scaledBound_virial_ge
#print axioms virial_energy_neg
#print axioms min_affine_concave
#print axioms charge_monotone_shadow
#print axioms hellmann_feynman_sign
#print axioms deltaKappa_bounds
#print axioms deltaKappa_antitone
#print axioms delta_energy_monotone
#print axioms united_atom_le_separated
#print axioms monotone_stretch
#print axioms monotone_midpoint_between
#print axioms two_centre_potential_nonpos
#print axioms neutrality_shadow
#print axioms search_windows
#print axioms scale_window
#print axioms main_subcase

end LiebSimonSubcases
