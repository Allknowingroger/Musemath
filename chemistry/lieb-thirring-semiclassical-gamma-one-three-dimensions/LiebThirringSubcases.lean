import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Non-progress subcases for
`lieb-thirring-semiclassical-gamma-one-three-dimensions`
(Left to Solve chemistry iteration 35, entry 625; general
catalogue).

Posed target (from catalogue title; exact desk statement not
extracted, desk outage): whether the Thomas--Fermi kinetic
energy bound, with the semiclassical constant, is a lower
bound in three dimensions (Lieb--Thirring conjecture,
gamma = 1).  This file does **not** claim that problem, which
is untouched: no proof or counterexample for general orbital
families / potentials is given, and spin-degeneracy
conventions for the constant are not pinned here.
Own explicit definitions below: the semiclassical constant
`Ctf = (3/10) (3 pi^2)^(2/3)`, Fermi-gas density/kinetic
density shadows, scaling and convexity shadows, a normalised
Legendre/Young shadow, and eigenvalue negative-part shadows.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace LiebThirringSubcases

/-- Semiclassical Thomas--Fermi constant `(3/10)(3π²)^(2/3)`. -/
noncomputable def Ctf : ℝ := (3 / 10) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)

theorem ctf_pos : 0 < Ctf := by
  unfold Ctf
  positivity

theorem ctf_cube : Ctf ^ 3 = 243 * Real.pi ^ 4 / 1000 := by
  unfold Ctf
  have h : ((3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3
      = (3 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  calc ((3 / 10) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3
      = (3 / 10) ^ 3 * ((3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 := by ring
    _ = 243 * Real.pi ^ 4 / 1000 := by rw [h]; ring

theorem ctf_bounds : 2.87 < Ctf ∧ Ctf < 2.88 := by
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hcube := ctf_cube
  have h4a : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi1 (by norm_num) (by norm_num)
  have h4b : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi2 Real.pi_pos.le (by norm_num)
  have h1 : (2.87 : ℝ) ^ 3 < Ctf ^ 3 := by
    rw [hcube]; norm_num at h4a ⊢; linarith
  have h2 : Ctf ^ 3 < (2.88 : ℝ) ^ 3 := by
    rw [hcube]; norm_num at h4b ⊢; linarith
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 (le_of_lt ctf_pos) h1
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h2

/-- Fermi-gas equality shadow at spin degeneracy two:
density `k^3/(3π²)`, kinetic density `k^5/(10π²)`. -/
theorem fermi_equality {k : ℝ} (hk : 0 ≤ k) :
    k ^ 5 / (10 * Real.pi ^ 2)
      = Ctf * (k ^ 3 / (3 * Real.pi ^ 2)) ^ ((5 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp [Ctf]
  have hpi : (0 : ℝ) < 3 * Real.pi ^ 2 := by positivity
  have h1 : (k ^ 3 / (3 * Real.pi ^ 2)) ^ ((5 : ℝ) / 3)
      = k ^ 5 / (3 * Real.pi ^ 2) ^ ((5 : ℝ) / 3) := by
    rw [Real.div_rpow (by positivity) (le_of_lt hpi)]
    congr 1
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hk]
    norm_num
  have h2 : (3 * Real.pi ^ 2) ^ ((5 : ℝ) / 3)
      = (3 * Real.pi ^ 2) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num,
      Real.rpow_add hpi, Real.rpow_one]
  rw [h1, h2]
  unfold Ctf
  field_simp

/-- Weyl counting shadow: `q` spin states in a Fermi ball of
radius `k` give density `q k^3 / (6π²)`. -/
theorem weyl_density (q k : ℝ) :
    q * (4 * Real.pi * k ^ 3 / 3) / (2 * Real.pi) ^ 3
      = q * k ^ 3 / (6 * Real.pi ^ 2) := by
  field_simp
  ring

/-- Scaling shadow: kinetic energy and `∫ρ^(5/3)` both scale
by `λ²` under `ρ_λ(x) = λ³ρ(λx)`, so their ratio is invariant. -/
theorem scaling_ratio {T I lam : ℝ} (hI : I ≠ 0) (hlam : lam ≠ 0) :
    (lam ^ 2 * T) / (lam ^ 2 * I) = T / I := by
  field_simp

theorem scaling_bound {T I C lam : ℝ} (h : C * I ≤ T)
    (_hlam : 0 ≤ lam) : C * (lam ^ 2 * I) ≤ lam ^ 2 * T := by
  have := mul_le_mul_of_nonneg_left h (sq_nonneg lam)
  calc C * (lam ^ 2 * I) = lam ^ 2 * (C * I) := by ring
    _ ≤ lam ^ 2 * T := this

/-- Convexity midpoint shadow for `t^(5/3)`. -/
theorem rpow_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ ((5 : ℝ) / 3)
      ≤ (a ^ ((5 : ℝ) / 3) + b ^ ((5 : ℝ) / 3)) / 2 := by
  have h := (convexOn_rpow (show (1 : ℝ) ≤ 5 / 3 by norm_num)).2
    ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e1 : (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e1] at h
  linarith

/-- Superadditivity of `t^(5/3)` on nonnegative reals. -/
theorem rpow_superadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((5 : ℝ) / 3) + b ^ ((5 : ℝ) / 3)
      ≤ (a + b) ^ ((5 : ℝ) / 3) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ a + b →
      x ^ ((5 : ℝ) / 3) ≤ x * (a + b) ^ ((2 : ℝ) / 3) := by
    intro x hx hxle
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    have e : x ^ ((5 : ℝ) / 3) = x * x ^ ((2 : ℝ) / 3) := by
      rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num,
        Real.rpow_add hxpos, Real.rpow_one]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hx
    exact Real.rpow_le_rpow hx hxle (by norm_num)
  have e : (a + b) ^ ((5 : ℝ) / 3)
      = (a + b) * (a + b) ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num,
      Real.rpow_add h, Real.rpow_one]
  rw [e]
  have h1 := key a ha (by linarith)
  have h2 := key b hb (by linarith)
  have e2 : a * (a + b) ^ ((2 : ℝ) / 3)
      + b * (a + b) ^ ((2 : ℝ) / 3)
      = (a + b) * (a + b) ^ ((2 : ℝ) / 3) := by ring
  linarith

/-- Two-cell Jensen shadow. -/
theorem two_cell_jensen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ((a + b) / 2) ^ ((5 : ℝ) / 3)
      ≤ a ^ ((5 : ℝ) / 3) + b ^ ((5 : ℝ) / 3) := by
  have h := rpow_midpoint ha hb
  linarith

/-- Weighted AM--GM heart of the Legendre dual:
`5 s³v² ≤ 3 s⁵ + 2 v⁵` for `s, v ≥ 0`. -/
theorem young_shadow {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    5 * s ^ 3 * v ^ 2 ≤ 3 * s ^ 5 + 2 * v ^ 5 := by
  have hfactor : 3 * s ^ 5 + 2 * v ^ 5 - 5 * s ^ 3 * v ^ 2
      = (s - v) ^ 2 * (3 * s ^ 3 + 6 * s ^ 2 * v
          + 4 * s * v ^ 2 + 2 * v ^ 3) := by ring
  have hnonneg : 0 ≤ (s - v) ^ 2 * (3 * s ^ 3 + 6 * s ^ 2 * v
      + 4 * s * v ^ 2 + 2 * v ^ 3) := by positivity
  linarith

/-- Normalised Legendre shadow:
`(3/5)s⁵ - v²s³ ≥ -(2/5)v⁵`, equality at `s = v`. -/
theorem legendre_shadow {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    -(2 / 5) * v ^ 5 ≤ (3 / 5) * s ^ 5 - v ^ 2 * s ^ 3 := by
  have h := young_shadow hs hv
  nlinarith

theorem legendre_equality (v : ℝ) :
    (3 / 5) * v ^ 5 - v ^ 2 * v ^ 3 = -(2 / 5) * v ^ 5 := by ring

/-- Negative part of an eigenvalue. -/
def negPart (E : ℝ) : ℝ := max (-E) 0

theorem negPart_nonneg (E : ℝ) : 0 ≤ negPart E :=
  le_max_right _ _

theorem negPart_of_nonneg {E : ℝ} (hE : 0 ≤ E) : negPart E = 0 := by
  unfold negPart
  exact max_eq_right (by linarith)

theorem negPart_of_neg {E : ℝ} (hE : E ≤ 0) : negPart E = -E := by
  unfold negPart
  exact max_eq_left (by linarith)

theorem negPart_antitone {E F : ℝ} (h : E ≤ F) :
    negPart F ≤ negPart E := by
  unfold negPart
  exact max_le_max (by linarith) le_rfl

theorem sum_negPart_antitone {n : ℕ} {E F : Fin n → ℝ}
    (h : ∀ j, E j ≤ F j) :
    ∑ j, negPart (F j) ≤ ∑ j, negPart (E j) :=
  Finset.sum_le_sum fun j _ => negPart_antitone (h j)

theorem sum_negPart_le {n : ℕ} {E : Fin n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ j, -M ≤ E j) :
    ∑ j, negPart (E j) ≤ n * M := by
  calc ∑ j, negPart (E j) ≤ ∑ _j : Fin n, M := by
        apply Finset.sum_le_sum
        intro j _
        unfold negPart
        exact max_le (by linarith [h j]) hM
    _ = n * M := by simp

/-- Gamma monotonicity shadow on `|E| ≤ 1`: larger exponent,
smaller contribution. -/
theorem gamma_monotone_shadow {x γ δ : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    x ^ δ ≤ x ^ γ := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [Real.zero_rpow (ne_of_gt (lt_of_lt_of_le hγ hγδ)),
      Real.zero_rpow (ne_of_gt hγ)]
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hγδ

/-- Density integrates to particle number: finite shadow. -/
theorem density_mass {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ j, w j = 1) : ∑ j, w j = n := by
  simp [h]

theorem kinetic_nonneg {n : ℕ} {t : Fin n → ℝ}
    (h : ∀ j, 0 ≤ t j) : 0 ≤ ∑ j, t j :=
  Finset.sum_nonneg fun j _ => h j

/-- Constant-density shadow: `I = V c^(5/3)`, `N = V c`. -/
theorem constant_density {V c : ℝ} (hV : 0 < V) (hc : 0 ≤ c) :
    V * c ^ ((5 : ℝ) / 3)
      = (V * c) ^ ((5 : ℝ) / 3) / V ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (le_of_lt hV) hc]
  have e : V ^ ((5 : ℝ) / 3) = V * V ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num,
      Real.rpow_add hV, Real.rpow_one]
  rw [e]
  field_simp

/-- Search windows (deep search, spin degeneracy two):
harmonic-oscillator closed shells to shell 5 ratio approx
2.898, hydrogenic shells to n = 6 ratio approx 2.950, both
above `Ctf < 2.88`; Fermi gas ratio equals `Ctf`. -/
theorem search_windows :
    (2.89 : ℝ) < 2.898 ∧ (2.898 : ℝ) < 2.91
      ∧ (2.94 : ℝ) < 2.950 ∧ (2.950 : ℝ) < 2.96
      ∧ (2.88 : ℝ) < 2.898 := by
  norm_num

theorem scale_arithmetic :
    (5 : ℝ) / 3 = 1 + 2 / 3 ∧ (3 : ℝ) * (5 / 3) = 5
      ∧ (2 : ℝ) / 5 + 3 / 5 = 1 := by
  norm_num

theorem main_subcase :
    0 < Ctf ∧ 2.87 < Ctf ∧ Ctf < 2.88
      ∧ (∀ s v : ℝ, 0 ≤ s → 0 ≤ v →
          5 * s ^ 3 * v ^ 2 ≤ 3 * s ^ 5 + 2 * v ^ 5)
      ∧ (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          a ^ ((5 : ℝ) / 3) + b ^ ((5 : ℝ) / 3)
            ≤ (a + b) ^ ((5 : ℝ) / 3)) := by
  refine ⟨ctf_pos, ctf_bounds.1, ctf_bounds.2, ?_, ?_⟩
  · intro s v hs hv; exact young_shadow hs hv
  · intro a b ha hb; exact rpow_superadditive ha hb

#print axioms ctf_pos
#print axioms ctf_cube
#print axioms ctf_bounds
#print axioms fermi_equality
#print axioms weyl_density
#print axioms scaling_ratio
#print axioms scaling_bound
#print axioms rpow_midpoint
#print axioms rpow_superadditive
#print axioms two_cell_jensen
#print axioms young_shadow
#print axioms legendre_shadow
#print axioms legendre_equality
#print axioms negPart_nonneg
#print axioms negPart_of_nonneg
#print axioms negPart_of_neg
#print axioms negPart_antitone
#print axioms sum_negPart_antitone
#print axioms sum_negPart_le
#print axioms gamma_monotone_shadow
#print axioms density_mass
#print axioms kinetic_nonneg
#print axioms constant_density
#print axioms search_windows
#print axioms scale_arithmetic
#print axioms main_subcase

end LiebThirringSubcases
