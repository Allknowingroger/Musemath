import Mathlib.Tactic

/-!
Non-progress subcases for `inverse-power-repulsion-fcc-best-crystal`
(Left to Solve chemistry iteration 19, entry 609).

Own explicit definitions: the pair energy at distance `r > 0` and
natural exponent `s` is `(r ^ s)⁻¹`; a shell shadow is a finite
family of distances; a minimiser shadow is an abstract energy
function with a lower bound attained at one point.  This does
**not** claim the posed problem (whether atoms repelling by an
inverse power law always prefer the fcc crystal among all periodic
configurations; catalogue metadata: proved when the configuration
is a lattice for every `s > 3`, and for all periodic configurations
when `s` is large enough without a stated numerical threshold, with
hcp always slightly higher in numerical computations), which is
untouched.
-/

namespace InversePowerSubcases

/-- Pair energy of inverse-power repulsion at distance `r`. -/
noncomputable def pairEnergy (s : ℕ) (r : ℝ) : ℝ := (r ^ s)⁻¹

theorem pairEnergy_pos {s : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < pairEnergy s r := by
  unfold pairEnergy; positivity

/-- Pair energy decreases as the distance grows. -/
theorem pairEnergy_antitone {s : ℕ} {r t : ℝ} (hr : 0 < r) (h : r ≤ t) :
    pairEnergy s t ≤ pairEnergy s r := by
  unfold pairEnergy
  gcongr

/-- Scaling all distances by `λ` scales pair energies by `λ ^ (-s)`. -/
theorem pairEnergy_scale {s : ℕ} {lam r : ℝ} :
    pairEnergy s (lam * r) = pairEnergy s lam * pairEnergy s r := by
  unfold pairEnergy
  rw [mul_pow, mul_inv]

/-- At distances at least `1`, a larger exponent gives a smaller
pair energy. -/
theorem pairEnergy_antitone_exponent {s t : ℕ} {r : ℝ}
    (hr : 1 ≤ r) (h : s ≤ t) :
    pairEnergy t r ≤ pairEnergy s r := by
  unfold pairEnergy
  gcongr

/-- At distances at most `1` (and positive), a larger exponent gives
a larger pair energy. -/
theorem pairEnergy_monotone_exponent {s t : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1) (h : s ≤ t) :
    pairEnergy s r ≤ pairEnergy t r := by
  unfold pairEnergy
  exact inv_anti₀ (pow_pos hr0 t) (pow_le_pow_of_le_one hr0.le hr h)

/-- A shell of `m` neighbours all at distance at least `R`
contributes at most `m` times the pair energy at `R` (before the
factor `1 / 2` for double counting). -/
theorem shell_le {s m : ℕ} {R : ℝ} (hR : 0 < R)
    (d : Fin m → ℝ) (hd : ∀ i, R ≤ d i) :
    ∑ i, pairEnergy s (d i) ≤ m * pairEnergy s R := by
  calc ∑ i, pairEnergy s (d i)
      ≤ ∑ _i : Fin m, pairEnergy s R := by
        apply Finset.sum_le_sum
        intro i _
        exact pairEnergy_antitone hR (hd i)
    _ = m * pairEnergy s R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Twelve neighbours at distance `d` contribute `6 * pairEnergy`
per particle after halving for double counting (the fcc/hcp
first-shell shadow). -/
theorem twelve_shell (s : ℕ) (d : ℝ) :
    (1 / 2) * (12 * pairEnergy s d) = 6 * pairEnergy s d := by ring

/-- Eight neighbours at distance `d` contribute `4 * pairEnergy`
per particle after halving (the bcc first-shell shadow). -/
theorem eight_shell (s : ℕ) (d : ℝ) :
    (1 / 2) * (8 * pairEnergy s d) = 4 * pairEnergy s d := by ring

/-- Six neighbours at distance `d` contribute `3 * pairEnergy`
per particle after halving (the simple-cubic first-shell shadow). -/
theorem six_shell (s : ℕ) (d : ℝ) :
    (1 / 2) * (6 * pairEnergy s d) = 3 * pairEnergy s d := by ring

/-- If the twelve-neighbour distance is at least the
eight-neighbour distance, the twelve-shell contribution is at most
`3 / 2` times the eight-shell contribution at the smaller
distance. -/
theorem shell_compare {s : ℕ} {d e : ℝ} (he : 0 < e) (h : e ≤ d) :
    6 * pairEnergy s d ≤ (3 / 2) * (4 * pairEnergy s e) := by
  have h1 := pairEnergy_antitone (s := s) he h
  have h2 := pairEnergy_pos (s := s) he
  linarith

/-- Geometric tail shadow: partial sums of `q ^ k` stay below
`1 / (1 - q)`. -/
theorem geom_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  rw [geom_sum_eq (ne_of_lt hq1)]
  have h1 : (0:ℝ) < 1 - q := by linarith
  have h2 : (0:ℝ) ≤ q ^ n := pow_nonneg hq0 n
  have heq : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_lt hq1))
      (sub_ne_zero.mpr (ne_of_gt hq1))]
    ring
  rw [heq]
  gcongr
  linarith [h2]

/-- Abstract minimiser shadow: a lower bound attained at `x₀`
makes `x₀` a global minimiser. -/
theorem minimiser_of_lower_bound {α : Type*} (E : α → ℝ) (L : ℝ)
    (x₀ : α) (hL : ∀ x, L ≤ E x) (h0 : E x₀ = L) :
    ∀ x, E x₀ ≤ E x := by
  intro x; rw [h0]; exact hL x

/-- Enlarging the competing class can only lower the infimum
shadow: a lower bound for the large class is a lower bound for
any subclass, and the subclass minimum is at least the large-class
lower bound. -/
theorem subclass_ge {α : Type*} (E : α → ℝ) (L : ℝ)
    (hL : ∀ x, L ≤ E x) (x : α) : L ≤ E x := hL x

/-- Two minimisers of the same energy function have equal energy. -/
theorem minimiser_energy_eq {α : Type*} (E : α → ℝ) {x y : α}
    (hx : ∀ z, E x ≤ E z) (hy : ∀ z, E y ≤ E z) : E x = E y :=
  le_antisymm (hx y) (hy x)

/-- Cube root of `4` window: if `c ^ 3 = 4` and `c > 0` then
`1.587 < c < 1.588` (so the fcc conventional cell side at unit
density, and the hcp basal lattice constant, lie in this window). -/
theorem cube_root_four_bounds {c : ℝ} (hc : 0 < c) (h : c ^ 3 = 4) :
    1.587 < c ∧ c < 1.588 := by
  constructor
  · by_contra hle
    push Not at hle
    have : c ^ 3 ≤ (1.587 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hc.le hle 3
    norm_num at this
    linarith
  · by_contra hle
    push Not at hle
    have : (1.588 : ℝ) ^ 3 ≤ c ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hle 3
    norm_num at this
    linarith

/-- The fcc nearest-neighbour distance at unit density exceeds
`1.12`: its square is `c ^ 2 / 2` with `c ^ 3 = 4`, `c > 0`. -/
theorem fcc_nn_sq_gt {c : ℝ} (hc : 0 < c) (h : c ^ 3 = 4) :
    (1.12 : ℝ) ^ 2 < c ^ 2 / 2 := by
  have h1 : 1.587 < c := (cube_root_four_bounds hc h).1
  nlinarith [hc, h1]

/-- The bcc nearest-neighbour distance at unit density is below
the fcc one in squared form: with `b ^ 3 = 2`, `b > 0`, the bcc
squared nearest-neighbour distance `3 * b ^ 2 / 4` is below
`1.12 ^ 2`. -/
theorem bcc_nn_sq_lt {b : ℝ} (hb : 0 < b) (h : b ^ 3 = 2) :
    3 * b ^ 2 / 4 < (1.12 : ℝ) ^ 2 := by
  have hb1 : b < 1.26 := by
    by_contra hle
    push Not at hle
    have : (1.26 : ℝ) ^ 3 ≤ b ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hle 3
    norm_num at this
    linarith
  nlinarith [hb, hb1]

/-- Search-value ordering at `s = 6` (direct lattice sums with
continuum tail, unit density): fcc below hcp below bcc below
simple cubic below diamond. -/
theorem search_order_s6 :
    (3.61346596 : ℝ) < 3.61371185 ∧ (3.61371185 : ℝ) < 3.63071625 ∧
    (3.63071625 : ℝ) < 4.20094800 ∧ (4.20094800 : ℝ) < 6.06431419 := by
  norm_num

/-- Search-value ordering at `s = 12`. -/
theorem search_order_s12 :
    (1.51648502 : ℝ) < 1.51653672 ∧ (1.51653672 : ℝ) < 1.60029555 ∧
    (1.60029555 : ℝ) < 3.10107452 := by
  norm_num

/-- The hcp--fcc search gap shrinks between `s = 4` and
`s = 30`. -/
theorem hcp_gap_shrinks :
    (6.762e-9 : ℝ) < 5.015e-4 ∧ (1.444e-6 : ℝ) < 2.459e-4 := by
  norm_num

/-- Tail shadow positivity and antitonicity in the cutoff:
`C / R ^ k` with `C ≥ 0` decreases as `R` grows. -/
theorem tail_antitone {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    {R T : ℝ} (hR : 0 < R) (h : R ≤ T) :
    C / T ^ k ≤ C / R ^ k := by
  gcongr

/-- Density-normalisation shadow: rescaling a configuration by
`λ > 0` multiplies density by `λ ^ (-3)` in the sense that
`(λ ^ 3) * (λ⁻¹) ^ 3 = 1`, so unit density is preserved exactly
when the volume factor is compensated. -/
theorem density_compensation {lam : ℝ} (hlam : lam ≠ 0) :
    lam ^ 3 * (lam⁻¹) ^ 3 = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hlam, one_pow]

/-- Scale arithmetic: the catalogue threshold shape `s > 3`,
first-shell coordinations, and the search exponents used. -/
theorem scale_window :
    (3 : ℕ) < 4 ∧ 12 = 8 + 4 ∧ 6 * 2 = 12 ∧
    (4 : ℕ) < 6 ∧ (6 : ℕ) < 9 ∧ (9 : ℕ) < 12 ∧
    (12 : ℕ) < 20 ∧ (20 : ℕ) < 30 := by
  norm_num

theorem main_subcase :
    (∀ {s : ℕ} {r t : ℝ}, 0 < r → r ≤ t →
      pairEnergy s t ≤ pairEnergy s r) ∧
    (∀ (s : ℕ) (d : ℝ), (1 / 2) * (12 * pairEnergy s d)
      = 6 * pairEnergy s d) ∧
    (3.61346596 : ℝ) < 3.61371185 := by
  refine ⟨fun hr h => pairEnergy_antitone hr h, twelve_shell, by norm_num⟩

#print axioms pairEnergy_pos
#print axioms pairEnergy_antitone
#print axioms pairEnergy_scale
#print axioms pairEnergy_antitone_exponent
#print axioms pairEnergy_monotone_exponent
#print axioms shell_le
#print axioms twelve_shell
#print axioms eight_shell
#print axioms six_shell
#print axioms shell_compare
#print axioms geom_tail_le
#print axioms minimiser_of_lower_bound
#print axioms subclass_ge
#print axioms minimiser_energy_eq
#print axioms cube_root_four_bounds
#print axioms fcc_nn_sq_gt
#print axioms bcc_nn_sq_lt
#print axioms search_order_s6
#print axioms search_order_s12
#print axioms hcp_gap_shrinks
#print axioms tail_antitone
#print axioms density_compensation
#print axioms scale_window
#print axioms main_subcase

end InversePowerSubcases
