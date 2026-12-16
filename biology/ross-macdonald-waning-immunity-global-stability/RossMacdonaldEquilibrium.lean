import Mathlib.Tactic

/-!
# Ross–Macdonald SIRS–SI: exact equilibrium characterisation

Iteration 43, Left to Solve biology problem
`ross-macdonald-waning-immunity-global-stability`.

Honest scope: this file does **not** prove global (or local) asymptotic
stability of the endemic equilibrium for `r₂ > 0` (the open problem),
does not exhibit a periodic orbit, and is explicitly non-progress
against it.  It proves the exact equilibrium algebra underlying the
statement, for all positive parameters and `δ ≥ 0`:

1. The disease-free equilibrium `(Λ_h/μ_h, 0, 0, Λ_v/μ_v, 0)` is an
   equilibrium.
2. Any equilibrium with `I_h, I_v > 0` necessarily has
   `R_h = r₁ I_h/(r₂+μ_h)`, `S_v = Λ_v/(μ_v+β_h I_h)`,
   `I_v = β_h Λ_v I_h/(μ_v (μ_v+β_h I_h))`,
   `S_h = a μ_v (μ_v+β_h I_h)/(β_v β_h Λ_v)` with
   `a = μ_h+δ+r₁`, and
   `I_h = Λ_h (1 - 1/R₀²)/K`, where
   `R₀² = β_v β_h Λ_h Λ_v/(μ_h μ_v² a)` is the squared basic
   reproduction number and
   `K = μ_h+δ+r₁μ_h/(r₂+μ_h) + a μ_h μ_v/(β_v Λ_v) > 0`;
   in particular `R₀² > 1` and the positive equilibrium is unique.
3. Conversely, if `R₀² > 1` those formulas give a positive
   equilibrium; hence no positive equilibrium exists for `R₀² ≤ 1`.

Stability, the ODE flow, and periodic orbits are not addressed.
-/

namespace RossMacdonald43

/-- `S_h' = Λ_h - β_v I_v S_h - μ_h S_h + r₂ R_h`. -/
noncomputable def rhsSh (Lh bv muh r2 Sh Iv Rh : ℝ) : ℝ :=
  Lh - bv * Iv * Sh - muh * Sh + r2 * Rh

/-- `I_h' = β_v I_v S_h - (μ_h+δ+r₁) I_h`. -/
noncomputable def rhsIh (bv muh del r1 Sh Ih Iv : ℝ) : ℝ :=
  bv * Iv * Sh - (muh + del + r1) * Ih

/-- `R_h' = r₁ I_h - (r₂+μ_h) R_h`. -/
noncomputable def rhsRh (r1 r2 muh Ih Rh : ℝ) : ℝ :=
  r1 * Ih - (r2 + muh) * Rh

/-- `S_v' = Λ_v - β_h S_v I_h - μ_v S_v`. -/
noncomputable def rhsSv (Lv bh muv Sv Ih : ℝ) : ℝ :=
  Lv - bh * Sv * Ih - muv * Sv

/-- `I_v' = β_h S_v I_h - μ_v I_v`. -/
noncomputable def rhsIv (bh muv Sv Ih Iv : ℝ) : ℝ :=
  bh * Sv * Ih - muv * Iv

/-- Squared basic reproduction number
`R₀² = β_v β_h Λ_h Λ_v/(μ_h μ_v² (μ_h+δ+r₁))`. -/
noncomputable def r0sq (Lh bv muh del r1 Lv bh muv : ℝ) : ℝ :=
  bv * bh * Lh * Lv / (muh * muv ^ 2 * (muh + del + r1))

/-- Positive coefficient `K` in the linear equation for `I_h`. -/
noncomputable def kCoeff (bv muh del r1 r2 Lv muv : ℝ) : ℝ :=
  muh + del + r1 * muh / (r2 + muh)
    + (muh + del + r1) * muh * muv / (bv * Lv)

/-- Endemic `I_h` value `Λ_h (1 - 1/R₀²)/K`. -/
noncomputable def iStar (Lh bv muh del r1 r2 Lv bh muv : ℝ) : ℝ :=
  Lh * (1 - 1 / r0sq Lh bv muh del r1 Lv bh muv)
    / kCoeff bv muh del r1 r2 Lv muv

section Equilibrium

variable {Lh bv muh del r1 r2 Lv bh muv Sh Ih Rh Sv Iv : ℝ}

/-- The disease-free equilibrium is an equilibrium. -/
theorem dfe_isEquilibrium (hmuh : muh ≠ 0) (hmuv : muv ≠ 0) :
    rhsSh Lh bv muh r2 (Lh / muh) 0 0 = 0
      ∧ rhsIh bv muh del r1 (Lh / muh) 0 0 = 0
      ∧ rhsRh r1 r2 muh 0 0 = 0
      ∧ rhsSv Lv bh muv (Lv / muv) 0 = 0
      ∧ rhsIv bh muv (Lv / muv) 0 0 = 0 := by
  refine ⟨?_, by simp [rhsIh], by simp [rhsRh], ?_, by simp [rhsIv]⟩
  · simp only [rhsSh]; field_simp; ring
  · simp only [rhsSv]; field_simp; ring

/-- Any equilibrium with `I_h, I_v > 0` has the explicit component
formulas, `I_h = iStar`, and forces `R₀² > 1`.  Hence the positive
equilibrium is unique when it exists. -/
theorem eq_of_positive_equilibrium
    (hLh : 0 < Lh) (hbv : 0 < bv) (hmuh : 0 < muh) (hdel : 0 ≤ del)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hLv : 0 < Lv) (hbh : 0 < bh)
    (hmuv : 0 < muv) (hIh : 0 < Ih) (_hIv : 0 < Iv)
    (heSh : rhsSh Lh bv muh r2 Sh Iv Rh = 0)
    (heIh : rhsIh bv muh del r1 Sh Ih Iv = 0)
    (heRh : rhsRh r1 r2 muh Ih Rh = 0)
    (heSv : rhsSv Lv bh muv Sv Ih = 0)
    (heIv : rhsIv bh muv Sv Ih Iv = 0) :
    Rh = r1 * Ih / (r2 + muh)
      ∧ Sv = Lv / (muv + bh * Ih)
      ∧ Iv = bh * Lv * Ih / (muv * (muv + bh * Ih))
      ∧ Sh = (muh + del + r1) * muv * (muv + bh * Ih) / (bv * bh * Lv)
      ∧ Ih = iStar Lh bv muh del r1 r2 Lv bh muv
      ∧ 1 < r0sq Lh bv muh del r1 Lv bh muv := by
  have ha : 0 < muh + del + r1 := by positivity
  have hden : (0:ℝ) < muv + bh * Ih := by positivity
  have hRh : Rh = r1 * Ih / (r2 + muh) := by
    have h : (r2 + muh) * Rh = r1 * Ih := by
      have := heRh; simp only [rhsRh] at this; linarith
    field_simp
    linarith [h]
  have hSv : Sv = Lv / (muv + bh * Ih) := by
    have h : Sv * (muv + bh * Ih) = Lv := by
      have := heSv; simp only [rhsSv] at this; linarith
    field_simp
    linarith [h]
  have hIv : Iv = bh * Lv * Ih / (muv * (muv + bh * Ih)) := by
    have h : muv * Iv = bh * Sv * Ih := by
      have := heIv; simp only [rhsIv] at this; linarith
    rw [hSv] at h
    field_simp at h ⊢
    linarith [h]
  have hSh : Sh = (muh + del + r1) * muv * (muv + bh * Ih)
      / (bv * bh * Lv) := by
    have h : bv * Iv * Sh = (muh + del + r1) * Ih := by
      have := heIh; simp only [rhsIh] at this; linarith
    rw [hIv] at h
    have hIhne : Ih ≠ 0 := hIh.ne'
    field_simp at h ⊢
    nlinarith [h]
  -- Key linear equation from the `S_h` equation.
  have hK : 0 < kCoeff bv muh del r1 r2 Lv muv := by
    unfold kCoeff
    positivity
  have hR : 0 < r0sq Lh bv muh del r1 Lv bh muv := by
    unfold r0sq
    positivity
  have key : kCoeff bv muh del r1 r2 Lv muv * Ih
      = Lh * (1 - 1 / r0sq Lh bv muh del r1 Lv bh muv) := by
    have h := heSh
    simp only [rhsSh] at h
    have hI : bv * Iv * Sh = (muh + del + r1) * Ih := by
      have := heIh; simp only [rhsIh] at this; linarith
    rw [hRh, hSh, hIv] at h
    unfold kCoeff r0sq
    field_simp at h ⊢
    nlinarith [h, hI]
  have hIhStar : Ih = iStar Lh bv muh del r1 r2 Lv bh muv := by
    unfold iStar
    rw [eq_div_iff hK.ne']
    linarith [key]
  have hR1 : 1 < r0sq Lh bv muh del r1 Lv bh muv := by
    by_contra hle
    push Not at hle
    have h1 : 1 - 1 / r0sq Lh bv muh del r1 Lv bh muv ≤ 0 := by
      have : 1 ≤ 1 / r0sq Lh bv muh del r1 Lv bh muv := by
        rw [le_div_iff₀ hR]
        simpa using hle
      linarith
    have : kCoeff bv muh del r1 r2 Lv muv * Ih ≤ 0 := by
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos hLh.le h1
    have : 0 < kCoeff bv muh del r1 r2 Lv muv * Ih :=
      mul_pos hK hIh
    linarith
  exact ⟨hRh, hSv, hIv, hSh, hIhStar, hR1⟩

/-- No equilibrium with `I_h, I_v > 0` exists when `R₀² ≤ 1`. -/
theorem no_positive_of_r0sq_le_one
    (hLh : 0 < Lh) (hbv : 0 < bv) (hmuh : 0 < muh) (hdel : 0 ≤ del)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hLv : 0 < Lv) (hbh : 0 < bh)
    (hmuv : 0 < muv) (hIh : 0 < Ih) (hIv : 0 < Iv)
    (hR : r0sq Lh bv muh del r1 Lv bh muv ≤ 1)
    (heSh : rhsSh Lh bv muh r2 Sh Iv Rh = 0)
    (heIh : rhsIh bv muh del r1 Sh Ih Iv = 0)
    (heRh : rhsRh r1 r2 muh Ih Rh = 0)
    (heSv : rhsSv Lv bh muv Sv Ih = 0)
    (heIv : rhsIv bh muv Sv Ih Iv = 0) : False := by
  have h := (eq_of_positive_equilibrium hLh hbv hmuh hdel hr1 hr2 hLv
    hbh hmuv hIh hIv heSh heIh heRh heSv heIv).2.2.2.2.2
  linarith

/-- Conversely, if `R₀² > 1` the explicit formulas give a positive
equilibrium. -/
theorem equilibrium_of_r0sq_gt_one
    (hLh : 0 < Lh) (hbv : 0 < bv) (hmuh : 0 < muh) (hdel : 0 ≤ del)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hLv : 0 < Lv) (hbh : 0 < bh)
    (hmuv : 0 < muv)
    (hR1 : 1 < r0sq Lh bv muh del r1 Lv bh muv) :
    let Ih := iStar Lh bv muh del r1 r2 Lv bh muv
    let Sh := (muh + del + r1) * muv * (muv + bh * Ih) / (bv * bh * Lv)
    let Rh := r1 * Ih / (r2 + muh)
    let Sv := Lv / (muv + bh * Ih)
    let Iv := bh * Lv * Ih / (muv * (muv + bh * Ih))
    0 < Ih ∧ 0 < Sh ∧ 0 < Rh ∧ 0 < Sv ∧ 0 < Iv
      ∧ rhsSh Lh bv muh r2 Sh Iv Rh = 0
      ∧ rhsIh bv muh del r1 Sh Ih Iv = 0
      ∧ rhsRh r1 r2 muh Ih Rh = 0
      ∧ rhsSv Lv bh muv Sv Ih = 0
      ∧ rhsIv bh muv Sv Ih Iv = 0 := by
  have ha : 0 < muh + del + r1 := by positivity
  have hK : 0 < kCoeff bv muh del r1 r2 Lv muv := by
    unfold kCoeff; positivity
  have hR : 0 < r0sq Lh bv muh del r1 Lv bh muv := by linarith
  have hIh : 0 < iStar Lh bv muh del r1 r2 Lv bh muv := by
    unfold iStar
    apply div_pos _ hK
    apply mul_pos hLh
    have : 1 / r0sq Lh bv muh del r1 Lv bh muv < 1 := by
      rw [div_lt_one hR]; exact hR1
    linarith
  simp only []
  refine ⟨hIh, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · -- S_h equation: reduces to the defining linear equation.
    have key : kCoeff bv muh del r1 r2 Lv muv
        * iStar Lh bv muh del r1 r2 Lv bh muv
        = Lh * (1 - 1 / r0sq Lh bv muh del r1 Lv bh muv) := by
      unfold iStar
      field_simp
    have hI : bv * (bh * Lv * iStar Lh bv muh del r1 r2 Lv bh muv
          / (muv * (muv + bh * iStar Lh bv muh del r1 r2 Lv bh muv)))
        * ((muh + del + r1) * muv
          * (muv + bh * iStar Lh bv muh del r1 r2 Lv bh muv)
          / (bv * bh * Lv))
        = (muh + del + r1) * iStar Lh bv muh del r1 r2 Lv bh muv := by
      field_simp
    simp only [rhsSh]
    unfold kCoeff r0sq at key
    field_simp at key ⊢
    nlinarith [key, hI]
  · simp only [rhsIh]
    field_simp
    ring
  · simp only [rhsRh]
    field_simp
    ring
  · simp only [rhsSv]
    field_simp
    ring
  · simp only [rhsIv]
    field_simp
    ring

end Equilibrium

#print axioms dfe_isEquilibrium
#print axioms eq_of_positive_equilibrium
#print axioms no_positive_of_r0sq_le_one
#print axioms equilibrium_of_r0sq_gt_one

end RossMacdonald43
