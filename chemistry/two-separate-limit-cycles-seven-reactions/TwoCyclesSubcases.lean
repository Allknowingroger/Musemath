import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
Non-progress subcases for
`two-separate-limit-cycles-seven-reactions`
(Left to Solve chemistry iteration 25, entry 615; algebraic limit
cycles / CRN chaos cluster).

Own explicit definitions: seven mass-action reactions between two
species are modelled by seven reaction terms
`u * k * x ^ a * y ^ b` in the first equation and
`v * k * x ^ a * y ^ b` in the second, together with a Brusselator
template, a Dulac-multiplier identity for a seven-monomial-slot
template, a Poincaré return-map displacement shadow, and a
Liénard energy identity.  This does **not** claim the posed
problem (whether seven reactions between two species can sustain
two separate oscillations), which is untouched.  Two-layer status
caveat: a verified Lean subcase is not a settlement of the posed
chemistry problem, "proof accepted · statement being verified"
elsewhere in the cluster is not settled chemistry, and this is a
File entry whose checker is not ready, so it cannot be settled on
the desk (explicit desk attempt returned `not_available`).
Chaos-definition audit: this is a planar problem, where the
Poincaré--Bendixson theorem (not proved here) would rule out
chaos for bounded trajectories; sensitive dependence and Devaney
chaos are recorded only as distinct predicates.  Disclosure: a
catalogue `known` field seen in an earlier iteration contains an
explicit degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.
-/

namespace TwoCyclesSubcases

/-- One mass-action reaction: rate constant `k`, stoichiometric
changes `u, v`, reactant exponents `a, b`. -/
structure Reaction where
  k : ℝ
  u : ℝ
  v : ℝ
  a : ℕ
  b : ℕ

/-- Contribution of a reaction to the first equation. -/
def rxnP (r : Reaction) (x y : ℝ) : ℝ := r.u * r.k * x ^ r.a * y ^ r.b

/-- Contribution of a reaction to the second equation. -/
def rxnQ (r : Reaction) (x y : ℝ) : ℝ := r.v * r.k * x ^ r.a * y ^ r.b

/-- First component of a seven-reaction two-species field. -/
def fieldP (rs : Fin 7 → Reaction) (x y : ℝ) : ℝ :=
  ∑ i, rxnP (rs i) x y

/-- Second component of a seven-reaction two-species field. -/
def fieldQ (rs : Fin 7 → Reaction) (x y : ℝ) : ℝ :=
  ∑ i, rxnQ (rs i) x y

theorem rxnP_nonneg {r : Reaction} {x y : ℝ}
    (hu : 0 ≤ r.u) (hk : 0 ≤ r.k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ rxnP r x y := by
  unfold rxnP
  positivity

/-- A reaction consuming the first species contributes nothing on
the face `x = 0`. -/
theorem rxnP_zero_x {r : Reaction} (ha : r.a ≠ 0) (y : ℝ) :
    rxnP r 0 y = 0 := by
  simp [rxnP, ha]

theorem rxnQ_zero_y {r : Reaction} (hb : r.b ≠ 0) (x : ℝ) :
    rxnQ r x 0 = 0 := by
  simp [rxnQ, hb]

/-- Boundary shadow: if every reaction contribution is
nonnegative on the face `x = 0`, the field points inward there. -/
theorem fieldP_boundary_nonneg {rs : Fin 7 → Reaction} {y : ℝ}
    (h : ∀ i, 0 ≤ rxnP (rs i) 0 y) : 0 ≤ fieldP rs 0 y :=
  Finset.sum_nonneg fun i _ => h i

theorem fieldQ_boundary_nonneg {rs : Fin 7 → Reaction} {x : ℝ}
    (h : ∀ i, 0 ≤ rxnQ (rs i) x 0) : 0 ≤ fieldQ rs x 0 :=
  Finset.sum_nonneg fun i _ => h i

/-- If every reaction consumes the first species, the first
component vanishes identically on `x = 0`. -/
theorem fieldP_zero_face {rs : Fin 7 → Reaction}
    (h : ∀ i, (rs i).a ≠ 0) (y : ℝ) : fieldP rs 0 y = 0 :=
  Finset.sum_eq_zero fun i _ => rxnP_zero_x (h i) y

/-- Conservation shadow: if every reaction conserves total
stoichiometry (`u + v = 0`), the field components sum to zero,
so trajectories lie on lines `x + y = const` and cannot form a
two-dimensional annulus of separate cycles. -/
theorem field_conservation {rs : Fin 7 → Reaction}
    (h : ∀ i, (rs i).u + (rs i).v = 0) (x y : ℝ) :
    fieldP rs x y + fieldQ rs x y = 0 := by
  unfold fieldP fieldQ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have hi := h i
  have : rxnP (rs i) x y + rxnQ (rs i) x y
      = ((rs i).u + (rs i).v) * ((rs i).k * x ^ (rs i).a * y ^ (rs i).b) := by
    unfold rxnP rxnQ; ring
  rw [this, hi]; simp

/-- A solution curve of the planar system. -/
def IsSolution (P Q : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt (fun s => (γ s).1) (P (γ t).1 (γ t).2) t ∧
    HasDerivAt (fun s => (γ s).2) (Q (γ t).1 (γ t).2) t

/-- Under total conservation, `x + y` has derivative zero along
every solution. -/
theorem conservation_deriv {P Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    (hPQ : ∀ x y, P x y + Q x y = 0) (hγ : IsSolution P Q γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s).1 + (γ s).2) 0 t := by
  have h := (hγ t).1.add (hγ t).2
  rwa [hPQ] at h

/-- Brusselator template, first component. -/
def brussP (a b x y : ℝ) : ℝ := a - (b + 1) * x + x ^ 2 * y

/-- Brusselator template, second component. -/
def brussQ (_a b x y : ℝ) : ℝ := b * x - x ^ 2 * y

theorem brussP_zero_face (a b y : ℝ) : brussP a b 0 y = a := by
  simp [brussP]

theorem brussQ_zero_face (a b x : ℝ) : brussQ a b x 0 = b * x := by
  simp [brussQ]

/-- The Brusselator components sum to `a - x`. -/
theorem bruss_sum (a b x y : ℝ) :
    brussP a b x y + brussQ a b x y = a - x := by
  unfold brussP brussQ; ring

/-- Hence any equilibrium has `x = a`: equilibria cannot be
separated in the first coordinate. -/
theorem bruss_equilibrium_x {a b x y : ℝ}
    (hP : brussP a b x y = 0) (hQ : brussQ a b x y = 0) : x = a := by
  have h := bruss_sum a b x y
  rw [hP, hQ] at h
  linarith

theorem bruss_equilibrium {a b : ℝ} (_ha : a ≠ 0) :
    brussP a b a (b / a) = 0 ∧ brussQ a b a (b / a) = 0 := by
  constructor
  · unfold brussP; field_simp; ring
  · unfold brussQ; field_simp; ring

/-- Jacobian trace at the Brusselator equilibrium is `b - 1 - a²`
(entries `b - 1` and `-a²`). -/
theorem bruss_trace (a b : ℝ) : (b - 1) + (-a ^ 2) = b - 1 - a ^ 2 := by
  ring

/-- Jacobian determinant at the equilibrium is `a²` (entries
`b - 1, a², -b, -a²`), positive for `a ≠ 0`: the Hopf
configuration. -/
theorem bruss_det (a b : ℝ) :
    (b - 1) * (-a ^ 2) - a ^ 2 * (-b) = a ^ 2 := by
  ring

theorem bruss_hopf_iff (a b : ℝ) : b - 1 - a ^ 2 = 0 ↔ b = 1 + a ^ 2 := by
  constructor <;> intro h <;> linarith

theorem bruss_trace_neg {a b : ℝ} (h : b < 1 + a ^ 2) :
    b - 1 - a ^ 2 < 0 := by linarith

/-- Dulac identity: for the seven-slot template
`P = a₀ + a₁x + a₂y + a₃x² + a₄xy + a₅y² + a₆x²y` and similarly
`Q`, the numerator of `div (P/(xy), Q/(xy))` over the common
denominator `x²y²` is `y (x Pₓ - P) + x (y Q_y - Q)`, and the
`xy` coefficient of `P` and the `xy, x²y` coefficients of `Q`
cancel.  A one-signed numerator would rule out every closed
orbit in the open quadrant by Dulac's criterion (not proved
here), let alone two separate ones. -/
theorem dulac_identity
    (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 x y : ℝ) :
    y * (x * (a1 + 2 * a3 * x + a4 * y + 2 * a6 * x * y)
        - (a0 + a1 * x + a2 * y + a3 * x ^ 2 + a4 * x * y
            + a5 * y ^ 2 + a6 * x ^ 2 * y))
      + x * (y * (b2 + b4 * x + 2 * b5 * y + b6 * x ^ 2)
        - (b0 + b1 * x + b2 * y + b3 * x ^ 2 + b4 * x * y
            + b5 * y ^ 2 + b6 * x ^ 2 * y))
    = y * (-a0 - a2 * y + a3 * x ^ 2 - a5 * y ^ 2 + a6 * x ^ 2 * y)
      + x * (-b0 - b1 * x - b3 * x ^ 2 + b5 * y ^ 2) := by
  ring

/-- Sign shadow: a negative Dulac numerator gives a negative
Dulac divergence in the open quadrant. -/
theorem dulac_sign {N x y : ℝ} (hN : N < 0) (hx : 0 < x) (hy : 0 < y) :
    N / (x ^ 2 * y ^ 2) < 0 :=
  div_neg_of_neg_of_pos hN (by positivity)

/-- Return-map shadow: a strictly antitone displacement function
has at most one zero, so it cannot encode two separate limit
cycles.  Two cycles need a displacement that changes sign at
least twice. -/
theorem displacement_at_most_one_zero {d : ℝ → ℝ} (hd : StrictAnti d)
    {r1 r2 : ℝ} (h1 : d r1 = 0) (h2 : d r2 = 0) : r1 = r2 := by
  rcases lt_trichotomy r1 r2 with h | h | h
  · have := hd h; rw [h1, h2] at this; exact absurd this (lt_irrefl 0)
  · exact h
  · have := hd h; rw [h1, h2] at this; exact absurd this (lt_irrefl 0)

theorem two_cycles_displacement {P : ℝ → ℝ}
    (hd : StrictAnti fun r => P r - r)
    {r1 r2 : ℝ} (h1 : P r1 = r1) (h2 : P r2 = r2) : r1 = r2 := by
  apply displacement_at_most_one_zero hd (r1 := r1) (r2 := r2) <;> simp [h1, h2]

/-- Nested cycles enclose a genuine annulus: the squared-radius
gap factors and is positive. -/
theorem nested_annulus_gap {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h : r1 < r2) :
    r2 ^ 2 - r1 ^ 2 = (r2 - r1) * (r2 + r1) ∧ 0 < r2 ^ 2 - r1 ^ 2 := by
  constructor
  · ring
  · nlinarith

/-- Liénard energy identity: along `x' = y - F x, y' = -x`, the
energy `(x² + y²)/2` has derivative `-x F x`. -/
theorem lienard_energy_identity (F : ℝ → ℝ) (x y : ℝ) :
    x * (y - F x) + y * (-x) = -x * F x := by ring

theorem lienard_energy_neg {F : ℝ → ℝ} {x y : ℝ} (h : 0 < x * F x) :
    x * (y - F x) + y * (-x) < 0 := by
  rw [lienard_energy_identity]; linarith

/-- Harnack oval bounds for algebraic curves: degree 4 allows at
most four ovals, degree 6 at most eleven (arithmetic only; an
algebraic limit cycle would lie on such a curve). -/
theorem harnack_values :
    (4 - 1) * (4 - 2) / 2 + 1 = 4 ∧ (6 - 1) * (6 - 2) / 2 + 1 = 11 := by
  decide

/-- Monomial slots: degree at most two in two variables has six
slots, degree at most three has ten. -/
theorem monomial_slots :
    Nat.choose (2 + 2) 2 = 6 ∧ Nat.choose (3 + 2) 2 = 10 := by
  decide

/-- Seven reactions into six quadratic monomial slots must share
a slot: two reactions have the same monomial type. -/
theorem seven_reactions_share_slot (f : Fin 7 → Fin 6) :
    ∃ i j, i ≠ j ∧ f i = f j :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

/-- Chaos-definition audit predicates for a planar flow. -/
def SensitiveDependence (Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ x, ∃ δ > 0, ∀ ε > 0, ∃ y, dist y x < ε ∧
    ∃ t ≥ 0, δ < dist (Φ t y) (Φ t x)

def DevaneyChaos (Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  SensitiveDependence Φ ∧
    (∀ x, ∀ ε > 0, ∃ y, dist y x < ε ∧ ∃ T > 0, Φ T y = y)

theorem devaney_implies_sensitive
    {Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (h : DevaneyChaos Φ) : SensitiveDependence Φ := h.1

/-- Scale arithmetic for the search window. -/
theorem scale_window : 1500 * 8 = 12000 ∧ 2500 * 6 = 15000 ∧
    1200 * 8 = 9600 := by
  decide

theorem main_subcase :
    (∀ a b x y : ℝ, brussP a b x y + brussQ a b x y = a - x) ∧
    Nat.choose (2 + 2) 2 = 6 :=
  ⟨fun a b x y => bruss_sum a b x y, by decide⟩

#print axioms rxnP_nonneg
#print axioms rxnP_zero_x
#print axioms rxnQ_zero_y
#print axioms fieldP_boundary_nonneg
#print axioms fieldQ_boundary_nonneg
#print axioms fieldP_zero_face
#print axioms field_conservation
#print axioms conservation_deriv
#print axioms brussP_zero_face
#print axioms brussQ_zero_face
#print axioms bruss_sum
#print axioms bruss_equilibrium_x
#print axioms bruss_equilibrium
#print axioms bruss_trace
#print axioms bruss_det
#print axioms bruss_hopf_iff
#print axioms bruss_trace_neg
#print axioms dulac_identity
#print axioms dulac_sign
#print axioms displacement_at_most_one_zero
#print axioms two_cycles_displacement
#print axioms nested_annulus_gap
#print axioms lienard_energy_identity
#print axioms lienard_energy_neg
#print axioms harnack_values
#print axioms monomial_slots
#print axioms seven_reactions_share_slot
#print axioms devaney_implies_sensitive
#print axioms scale_window
#print axioms main_subcase

end TwoCyclesSubcases
