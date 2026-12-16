import Mathlib.Tactic

/-!
# Oncolytic virotherapy (Abernathy–Abernathy–Stevens): equilibria

Iteration 46, Left to Solve biology problem
`oncolytic-virotherapy-abernathy-conjecture`.

Honest scope: this file does **not** prove or disprove either part of
the Abernathy–Abernathy–Stevens global-dynamics conjecture: no global
asymptotic stability of the positive equilibrium for `N₀ < N < δ_V`,
no attracting periodic orbit for `0 < N < N₀`, no Hopf/Routh–Hurwitz
analysis, and nothing at the fitted parameter values specifically.
It is explicitly non-progress against that open problem (the paper
already states the equilibrium picture used here).

What is proved, for **general positive parameters**
`γ, δ_I, c, δ_E, α, δ_V > 0` and infusion rate `N > 0`, for the
system

  U' = U(1-I-U) - UV - UE
  I' = UV - γIE - δ_I·I
  E' = cI - δ_E·E
  V' = N + αδ_I·I - δ_V·V

is the exact equilibrium classification:

1. `cure_isEq`: the cure state `(0,0,0,N/δ_V)` is always an
   equilibrium.
2. `eq_classification`: every nonnegative equilibrium is either the
   cure state or strictly positive in all components, and the latter
   forces `N < δ_V`.
3. `exists_pos_eq`: if `0 < N < δ_V` a strictly positive equilibrium
   exists (intermediate value theorem applied to the concave scalar
   quadratic obtained by eliminating `U, E, V` in favour of `I`).
4. `unique_pos_eq`: the strictly positive equilibrium is unique
   (the scalar equation is a concave quadratic with positive constant
   term, so it has at most one positive root).
5. `no_pos_eq_of_ge`: if `N ≥ δ_V` there is no strictly positive
   equilibrium.
-/

namespace Oncolytic46

/-- Equilibrium equations of the Abernathy–Abernathy–Stevens system.
Parameters `γ dI c dE α dV`, infusion rate `N`, state `(U, I, E, V)`. -/
def IsEq (γ dI c dE α dV N U I E V : ℝ) : Prop :=
  U * (1 - I - U) - U * V - U * E = 0 ∧
  U * V - γ * I * E - dI * I = 0 ∧
  c * I - dE * E = 0 ∧
  N + α * dI * I - dV * V = 0

/-- A concave quadratic with positive constant term, written as
`a x² - b x - c₀ = 0` with `a, c₀ > 0`, has at most one positive
root. -/
theorem quad_unique {a b c₀ x y : ℝ} (ha : 0 < a) (hc : 0 < c₀)
    (hx : 0 < x) (hy : 0 < y)
    (hxe : a * x ^ 2 - b * x - c₀ = 0)
    (hye : a * y ^ 2 - b * y - c₀ = 0) : x = y := by
  have hfactor : (x - y) * (a * (x + y) - b) = 0 := by
    have h := congrArg (·) (sub_eq_zero.mpr (hxe.trans hye.symm))
    nlinarith [h]
  have hax : b < a * x := by
    have h1 : a * x ^ 2 = b * x + c₀ := by linarith
    have h2 : (a * x) * x = (b + c₀ / x) * x := by
      field_simp
      nlinarith [h1]
    have h3 : a * x = b + c₀ / x :=
      mul_right_cancel₀ (ne_of_gt hx) h2
    have h4 : 0 < c₀ / x := div_pos hc hx
    linarith
  have hpos : 0 < a * (x + y) - b := by nlinarith [ha, hy, hax]
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · linarith

/-- The cure state is always an equilibrium. -/
theorem cure_isEq {γ dI c dE α dV N : ℝ} (hdV : dV ≠ 0) :
    IsEq γ dI c dE α dV N 0 0 0 (N / dV) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  field_simp
  ring

/-- Data extracted from a strictly positive equilibrium: `E, V, U`
are affine functions of `I`, `N < dV`, and `I` is a positive root of
the concave scalar quadratic.  Here `k = c/dE`, `m = α·dI/dV`,
`v₀ = N/dV`, `A = 1 - v₀`, `B = 1 + m + k`. -/
theorem pos_eq_data {γ dI c dE α dV N U I E V : ℝ}
    (hγ : 0 < γ) (hdI : 0 < dI) (hc : 0 < c) (hdE : 0 < dE)
    (hα : 0 < α) (hdV : 0 < dV) (hN : 0 < N)
    (hU : 0 < U) (hI : 0 < I) (hE : 0 < E) (hV : 0 < V)
    (h : IsEq γ dI c dE α dV N U I E V) :
    E = (c / dE) * I ∧
    V = N / dV + (α * dI / dV) * I ∧
    U = (1 - N / dV) - (1 + α * dI / dV + c / dE) * I ∧
    N < dV ∧
    ((1 + α * dI / dV + c / dE) * (α * dI / dV) + γ * (c / dE)) * I ^ 2
      - ((α * dI / dV) * (1 - N / dV)
          - (1 + α * dI / dV + c / dE) * (N / dV) - dI) * I
      - (1 - N / dV) * (N / dV) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hEeq : E = (c / dE) * I := by
    field_simp
    linarith
  have hVeq : V = N / dV + (α * dI / dV) * I := by
    field_simp
    linarith
  have hUeq : U = 1 - I - V - E := by
    have : U * (1 - I - U - V - E) = 0 := by nlinarith [h1]
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hUlt : U < 1 - V := by
    rw [hUeq]; linarith
  have hVlt : V < 1 := by linarith
  have hNlt : N < dV := by
    have h5 : N / dV < V := by
      rw [hVeq]
      have : 0 < (α * dI / dV) * I := by positivity
      linarith
    have h6 : N / dV < 1 := lt_trans h5 hVlt
    have := (div_lt_one hdV).mp h6
    linarith
  have hUaff : U = (1 - N / dV) - (1 + α * dI / dV + c / dE) * I := by
    rw [hUeq, hEeq, hVeq]; ring
  refine ⟨hEeq, hVeq, hUaff, hNlt, ?_⟩
  rw [hUaff, hVeq, hEeq] at h2
  nlinarith [h2]

/-- Every nonnegative equilibrium (for `N > 0`) is either the cure
state or strictly positive in all components, and the latter forces
`N < dV`. -/
theorem eq_classification {γ dI c dE α dV N U I E V : ℝ}
    (hγ : 0 < γ) (hdI : 0 < dI) (hc : 0 < c) (hdE : 0 < dE)
    (hα : 0 < α) (hdV : 0 < dV) (hN : 0 < N)
    (hU : 0 ≤ U) (hI : 0 ≤ I) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (h : IsEq γ dI c dE α dV N U I E V) :
    (U = 0 ∧ I = 0 ∧ E = 0 ∧ V = N / dV) ∨
    (0 < U ∧ 0 < I ∧ 0 < E ∧ 0 < V ∧ N < dV) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hEeq : E = (c / dE) * I := by
    field_simp
    linarith
  have hVeq : V = N / dV + (α * dI / dV) * I := by
    field_simp
    linarith
  rcases eq_or_lt_of_le hI with hI0 | hIpos
  · left
    have hI' : I = 0 := hI0.symm
    subst hI'
    simp at hEeq hVeq
    have hVpos : 0 < V := by rw [hVeq]; positivity
    have hU0 : U = 0 := by
      have : U * V = 0 := by nlinarith [h2]
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · linarith
    exact ⟨hU0, rfl, hEeq, hVeq⟩
  · right
    have hEpos : 0 < E := by rw [hEeq]; positivity
    have hVpos : 0 < V := by
      rw [hVeq]
      have h5 : 0 < N / dV := by positivity
      have h6 : 0 ≤ (α * dI / dV) * I := by positivity
      linarith
    have hUpos : 0 < U := by
      have h5 : U * V = γ * I * E + dI * I := by linarith
      have h6 : 0 < γ * I * E + dI * I := by positivity
      nlinarith [h5, h6, hVpos, hU]
    have hdata := pos_eq_data hγ hdI hc hdE hα hdV hN hUpos hIpos
      hEpos hVpos ⟨h1, h2, h3, h4⟩
    exact ⟨hUpos, hIpos, hEpos, hVpos, hdata.2.2.2.1⟩

/-- If `0 < N < dV`, a strictly positive equilibrium exists. -/
theorem exists_pos_eq {γ dI c dE α dV N : ℝ}
    (hγ : 0 < γ) (hdI : 0 < dI) (hc : 0 < c) (hdE : 0 < dE)
    (hα : 0 < α) (hdV : 0 < dV) (hN : 0 < N) (hNlt : N < dV) :
    ∃ U I E V, 0 < U ∧ 0 < I ∧ 0 < E ∧ 0 < V ∧
      IsEq γ dI c dE α dV N U I E V := by
  set k := c / dE with hk
  set m := α * dI / dV with hm
  set v₀ := N / dV with hv₀
  set A := 1 - v₀ with hA
  set B := 1 + m + k with hB
  have hkpos : 0 < k := by rw [hk]; positivity
  have hmpos : 0 < m := by rw [hm]; positivity
  have hv₀pos : 0 < v₀ := by rw [hv₀]; positivity
  have hv₀lt : v₀ < 1 := by
    rw [hv₀, div_lt_one hdV]; exact hNlt
  have hApos : 0 < A := by rw [hA]; linarith
  have hBpos : 0 < B := by rw [hB]; linarith [hmpos, hkpos]
  -- Scalar function: F i = U(i)·V(i) - γ·i·E(i) - dI·i with
  -- U(i) = A - B·i, V(i) = v₀ + m·i, E(i) = k·i.
  set F : ℝ → ℝ := fun i => (A - B * i) * (v₀ + m * i) - γ * i * (k * i)
    - dI * i with hF
  have hF0 : F 0 = A * v₀ := by rw [hF]; simp
  have hF0pos : 0 < F 0 := by rw [hF0]; positivity
  have hFend : F (A / B) < 0 := by
    have hAB : 0 < A / B := div_pos hApos hBpos
    have heq : F (A / B) = -γ * (A / B) * (k * (A / B)) - dI * (A / B) := by
      rw [hF]
      simp only []
      have : A - B * (A / B) = 0 := by field_simp; ring
      rw [this]; ring
    rw [heq]
    have h5 : 0 < γ * (A / B) * (k * (A / B)) := by positivity
    have h6 : 0 < dI * (A / B) := by positivity
    linarith
  have hcont : ContinuousOn F (Set.Icc 0 (A / B)) := by
    rw [hF]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (F (A / B)) (F 0) :=
    ⟨le_of_lt hFend, le_of_lt hF0pos⟩
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    intermediate_value_Icc' (le_of_lt (div_pos hApos hBpos)) hcont hmem
  have hi0 : 0 < i := by
    rcases eq_or_lt_of_le hi_mem.1 with h0 | h0
    · exfalso
      rw [← h0] at hi_eq
      linarith [hi_eq, hF0pos]
    · exact h0
  have hiend : i < A / B := by
    rcases eq_or_lt_of_le hi_mem.2 with h0 | h0
    · exfalso
      rw [h0] at hi_eq
      linarith [hi_eq, hFend]
    · exact h0
  refine ⟨A - B * i, i, k * i, v₀ + m * i, ?_, hi0, by positivity,
    by positivity, ?_, ?_, ?_, ?_⟩
  · have : B * i < A := by
      have := (lt_div_iff₀ hBpos).mp hiend
      linarith [this]
    linarith
  · -- U-equation: 1 - i - U - V - E = 0 by construction of A, B.
    have hsum : 1 - i - (A - B * i) - (v₀ + m * i) - k * i = 0 := by
      rw [hA, hB]; ring
    nlinarith [hsum]
  · -- I-equation is exactly F i = 0.
    have : F i = 0 := hi_eq
    rw [hF] at this
    simp only [] at this
    nlinarith [this]
  · -- E-equation.
    rw [hk]
    field_simp
    ring
  · -- V-equation.
    rw [hv₀, hm]
    field_simp
    ring

/-- The strictly positive equilibrium, when it exists, is unique. -/
theorem unique_pos_eq {γ dI c dE α dV N U₁ I₁ E₁ V₁ U₂ I₂ E₂ V₂ : ℝ}
    (hγ : 0 < γ) (hdI : 0 < dI) (hc : 0 < c) (hdE : 0 < dE)
    (hα : 0 < α) (hdV : 0 < dV) (hN : 0 < N)
    (hU₁ : 0 < U₁) (hI₁ : 0 < I₁) (hE₁ : 0 < E₁) (hV₁ : 0 < V₁)
    (hU₂ : 0 < U₂) (hI₂ : 0 < I₂) (hE₂ : 0 < E₂) (hV₂ : 0 < V₂)
    (h₁ : IsEq γ dI c dE α dV N U₁ I₁ E₁ V₁)
    (h₂ : IsEq γ dI c dE α dV N U₂ I₂ E₂ V₂) :
    U₁ = U₂ ∧ I₁ = I₂ ∧ E₁ = E₂ ∧ V₁ = V₂ := by
  obtain ⟨hE₁eq, hV₁eq, hU₁eq, -, hquad₁⟩ :=
    pos_eq_data hγ hdI hc hdE hα hdV hN hU₁ hI₁ hE₁ hV₁ h₁
  obtain ⟨hE₂eq, hV₂eq, hU₂eq, hNlt, hquad₂⟩ :=
    pos_eq_data hγ hdI hc hdE hα hdV hN hU₂ hI₂ hE₂ hV₂ h₂
  have ha : 0 < (1 + α * dI / dV + c / dE) * (α * dI / dV)
      + γ * (c / dE) := by positivity
  have hc₀ : 0 < (1 - N / dV) * (N / dV) := by
    have h5 : N / dV < 1 := (div_lt_one hdV).mpr hNlt
    have h6 : 0 < N / dV := by positivity
    positivity
  have hIeq : I₁ = I₂ := quad_unique ha hc₀ hI₁ hI₂ hquad₁ hquad₂
  refine ⟨?_, hIeq, ?_, ?_⟩
  · rw [hU₁eq, hU₂eq, hIeq]
  · rw [hE₁eq, hE₂eq, hIeq]
  · rw [hV₁eq, hV₂eq, hIeq]

/-- If `N ≥ dV` (and `N > 0`), there is no strictly positive
equilibrium. -/
theorem no_pos_eq_of_ge {γ dI c dE α dV N U I E V : ℝ}
    (hγ : 0 < γ) (hdI : 0 < dI) (hc : 0 < c) (hdE : 0 < dE)
    (hα : 0 < α) (hdV : 0 < dV) (hN : 0 < N) (hNge : dV ≤ N)
    (hU : 0 < U) (hI : 0 < I) (hE : 0 < E) (hV : 0 < V)
    (h : IsEq γ dI c dE α dV N U I E V) : False := by
  have hdata := pos_eq_data hγ hdI hc hdE hα hdV hN hU hI hE hV h
  linarith [hdata.2.2.2.1]

end Oncolytic46

#print axioms Oncolytic46.quad_unique
#print axioms Oncolytic46.cure_isEq
#print axioms Oncolytic46.pos_eq_data
#print axioms Oncolytic46.eq_classification
#print axioms Oncolytic46.exists_pos_eq
#print axioms Oncolytic46.unique_pos_eq
#print axioms Oncolytic46.no_pos_eq_of_ge
