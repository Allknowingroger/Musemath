import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Non-progress subcases for `chem-chaos-six-terms-few-quadratic`
(Left to Solve chemistry iteration 24, entry 614; algebraic limit
cycles / CRN chaos cluster).

Own explicit definitions: a six-term three-species system with
three quadratic terms is modelled here by the template
`F x = (a x₀ + b x₁x₂, c x₁ + d x₂x₀, e x₂ + f x₀x₁)`
(three linear terms, three quadratic terms), together with
term-counting and boundary-invariance shadows for the two-quadratic
case.  This does **not** claim the posed problem (whether six-term
chemical systems with only two or three quadratic terms can be
chaotic), which is untouched: no definition of chaos from the brief
was extracted, and the chaos-definition audit below records only
that sensitive dependence, Devaney chaos and a positive Lyapunov
exponent are different formal targets, none settled here.
Two-layer status caveat: a verified Lean subcase is not a
settlement of the posed chemistry problem, "proof accepted ·
statement being verified" elsewhere in the cluster is not settled
chemistry, and File entries in the cluster whose checker is not
ready cannot be settled on the desk.  Disclosure: a catalogue
`known` field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or copied,
and `known` fields were not printed in this iteration.
-/

namespace SixTermsSubcases

open Topology

/-- Six-term template: three linear and three quadratic terms. -/
def field6 (a b c d e f : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun x => ![a * x 0 + b * x 1 * x 2,
             c * x 1 + d * x 2 * x 0,
             e * x 2 + f * x 0 * x 1]

/-- A solution curve of `x' = F x`. -/
def IsSolution (F : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (γ : ℝ → (Fin 3 → ℝ)) : Prop :=
  ∀ t i, HasDerivAt (fun s => γ s i) (F (γ t) i) t

theorem field6_zero (a b c d e f : ℝ) : field6 a b c d e f 0 = 0 := by
  ext i
  fin_cases i <;> simp [field6]

/-- Boundary invariance shadow: if the quadratic coefficients are
nonnegative, each component of the field is nonnegative on the
corresponding face of the positive orthant, so the orthant is
formally inward-pointing for this template. -/
theorem field6_boundary_nonneg {a b c d e f : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hf : 0 ≤ f)
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (x 0 = 0 → 0 ≤ field6 a b c d e f x 0) ∧
    (x 1 = 0 → 0 ≤ field6 a b c d e f x 1) ∧
    (x 2 = 0 → 0 ≤ field6 a b c d e f x 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [field6, h]
    exact mul_nonneg (mul_nonneg hb (hx 1)) (hx 2)
  · simp [field6, h]
    exact mul_nonneg (mul_nonneg hd (hx 2)) (hx 0)
  · simp [field6, h]
    exact mul_nonneg (mul_nonneg hf (hx 0)) (hx 1)

/-- Coordinate axes are invariant lines for the template. -/
theorem field6_axis0 (a b c d e f s : ℝ) :
    field6 a b c d e f ![s, 0, 0] = ![a * s, 0, 0] := by
  ext i
  fin_cases i <;> simp [field6]

theorem field6_axis1 (a b c d e f s : ℝ) :
    field6 a b c d e f ![0, s, 0] = ![0, c * s, 0] := by
  ext i
  fin_cases i <;> simp [field6]

theorem field6_axis2 (a b c d e f s : ℝ) :
    field6 a b c d e f ![0, 0, s] = ![0, 0, e * s] := by
  ext i
  fin_cases i <;> simp [field6]

/-- Energy identity: `⟨x, F x⟩` for the template.  The cubic
coefficient is exactly `b + d + f`. -/
theorem field6_energy (a b c d e f : ℝ) (x : Fin 3 → ℝ) :
    x 0 * field6 a b c d e f x 0 + x 1 * field6 a b c d e f x 1 +
      x 2 * field6 a b c d e f x 2
    = a * x 0 ^ 2 + c * x 1 ^ 2 + e * x 2 ^ 2
      + (b + d + f) * (x 0 * x 1 * x 2) := by
  simp [field6]
  ring

/-- Equilibrium necessary condition, obtained by multiplying the
three equilibrium equations by `x₀, x₁, x₂` and adding. -/
theorem field6_equilibrium_energy {a b c d e f : ℝ} {x : Fin 3 → ℝ}
    (hx : field6 a b c d e f x = 0) :
    a * x 0 ^ 2 + c * x 1 ^ 2 + e * x 2 ^ 2
      + (b + d + f) * (x 0 * x 1 * x 2) = 0 := by
  have h := field6_energy a b c d e f x
  rw [hx] at h
  simpa using h.symm

/-- Non-chaos-flavoured subcase at equilibrium level: with all
linear coefficients strictly negative and cubic coefficient zero,
the origin is the only equilibrium. -/
theorem field6_unique_equilibrium {a b c d e f : ℝ}
    (ha : a < 0) (hc : c < 0) (he : e < 0) (hsum : b + d + f = 0)
    {x : Fin 3 → ℝ} (hx : field6 a b c d e f x = 0) : x = 0 := by
  have h := field6_equilibrium_energy hx
  rw [hsum] at h
  simp only [zero_mul, add_zero] at h
  have h0 : x 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hne
    have h1 : a * x 0 ^ 2 < 0 := mul_neg_of_neg_of_pos ha hpos
    have h2 : c * x 1 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
    have h3 : e * x 2 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg he.le (sq_nonneg _)
    linarith
  have h1 : x 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hne
    have h1' : c * x 1 ^ 2 < 0 := mul_neg_of_neg_of_pos hc hpos
    have h2 : a * x 0 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    have h3 : e * x 2 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg he.le (sq_nonneg _)
    linarith
  have h2 : x 2 = 0 := by
    by_contra hne
    have hpos : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hne
    have h1' : e * x 2 ^ 2 < 0 := mul_neg_of_neg_of_pos he hpos
    have h2' : a * x 0 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    have h3 : c * x 1 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
    linarith
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Same conclusion with all linear coefficients strictly positive. -/
theorem field6_unique_equilibrium_pos {a b c d e f : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hsum : b + d + f = 0)
    {x : Fin 3 → ℝ} (hx : field6 a b c d e f x = 0) : x = 0 := by
  have h := field6_equilibrium_energy hx
  rw [hsum] at h
  simp only [zero_mul, add_zero] at h
  have key : ∀ (u v : ℝ), 0 < u → u * v ^ 2 = 0 → v = 0 := by
    intro u v hu huv
    rcases mul_eq_zero.mp huv with h' | h'
    · linarith
    · exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h'
  have h0 : a * x 0 ^ 2 = 0 := by
    have h2 : 0 ≤ c * x 1 ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    have h3 : 0 ≤ e * x 2 ^ 2 :=
      mul_nonneg he.le (sq_nonneg _)
    have h1 : 0 ≤ a * x 0 ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    linarith
  have h1 : c * x 1 ^ 2 = 0 := by
    have h2 : 0 ≤ a * x 0 ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    have h3 : 0 ≤ e * x 2 ^ 2 :=
      mul_nonneg he.le (sq_nonneg _)
    have h1' : 0 ≤ c * x 1 ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    linarith
  have h2 : e * x 2 ^ 2 = 0 := by
    have h2' : 0 ≤ a * x 0 ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    have h3 : 0 ≤ c * x 1 ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    have h1' : 0 ≤ e * x 2 ^ 2 :=
      mul_nonneg he.le (sq_nonneg _)
    linarith
  ext i
  fin_cases i <;> simp [key a (x 0) ha h0, key c (x 1) hc h1,
    key e (x 2) he h2]

/-- Derivative of the energy `½‖γ‖²` along a solution, in
coordinates. -/
theorem energy_deriv {a b c d e f : ℝ} {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsSolution (field6 a b c d e f) γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s 0 ^ 2 + γ s 1 ^ 2 + γ s 2 ^ 2) / 2)
      (a * γ t 0 ^ 2 + c * γ t 1 ^ 2 + e * γ t 2 ^ 2
        + (b + d + f) * (γ t 0 * γ t 1 * γ t 2)) t := by
  have hcoord : ∀ i, HasDerivAt (fun s => γ s i)
      (field6 a b c d e f (γ t) i) t := by
    intro i
    exact hγ t i
  have h0 := (hcoord 0).pow 2
  have h1 := (hcoord 1).pow 2
  have h2 := (hcoord 2).pow 2
  have hsum := ((h0.add h1).add h2).div_const 2
  have heq : (fun s => (γ s 0 ^ 2 + γ s 1 ^ 2 + γ s 2 ^ 2) / 2)
      =ᶠ[𝓝 t] (fun x => ((fun s => γ s 0) ^ 2 + (fun s => γ s 1) ^ 2
        + (fun s => γ s 2) ^ 2) x / 2) :=
    Filter.EventuallyEq.of_eq (funext fun s => by
      simp [Pi.pow_apply, Pi.add_apply])
  have hcong := hsum.congr_of_eventuallyEq heq
  refine hcong.congr_deriv ?_
  simp [field6]
  ring

/-- Energy decay subcase: negative linear coefficients bounded
away from zero and vanishing cubic coefficient force the energy
derivative below `-m` times the squared norm.  In particular no
nonzero periodic orbit or chaotic attractor exists in this
subcase; the formal statement recorded here is the derivative
bound itself. -/
theorem energy_decay_bound {a b c d e f m : ℝ}
    (ha : a ≤ -m) (hc : c ≤ -m) (he : e ≤ -m)
    (hsum : b + d + f = 0) (x : Fin 3 → ℝ) :
    a * x 0 ^ 2 + c * x 1 ^ 2 + e * x 2 ^ 2
        + (b + d + f) * (x 0 * x 1 * x 2)
      ≤ -m * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [hsum]
  simp only [zero_mul, add_zero]
  have h0 : a * x 0 ^ 2 ≤ -m * x 0 ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h1 : c * x 1 ^ 2 ≤ -m * x 1 ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have h2 : e * x 2 ^ 2 ≤ -m * x 2 ^ 2 :=
    mul_le_mul_of_nonneg_right he (sq_nonneg _)
  linarith

/-- Algebraic divergence of the template is the constant
`a + c + e`: each quadratic term is independent of its own
coordinate.  Recorded as the volume-factor derivative shadow. -/
theorem volume_factor_deriv (a c e t : ℝ) :
    HasDerivAt (fun s => Real.exp ((a + c + e) * s))
      ((a + c + e) * Real.exp ((a + c + e) * t)) t := by
  have h := (Real.hasDerivAt_exp ((a + c + e) * t)).comp t
    ((hasDerivAt_id t).const_mul (a + c + e))
  refine h.congr_deriv ?_
  ring

/-- If the divergence is negative, the volume factor is below
one at every positive time: no volume-preserving chaos in this
subcase. -/
theorem volume_factor_lt_one {a c e t : ℝ}
    (hdiv : a + c + e < 0) (ht : 0 < t) :
    Real.exp ((a + c + e) * t) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos hdiv ht

/-- Two-quadratic shadow: setting one quadratic coefficient to
zero leaves a five-term field whose energy cubic coefficient is
the sum of the remaining two. -/
theorem field6_two_quadratic_energy (a b c d e : ℝ) (x : Fin 3 → ℝ) :
    x 0 * field6 a b c d e 0 x 0 + x 1 * field6 a b c d e 0 x 1 +
      x 2 * field6 a b c d e 0 x 2
    = a * x 0 ^ 2 + c * x 1 ^ 2 + e * x 2 ^ 2
      + (b + d) * (x 0 * x 1 * x 2) := by
  have h := field6_energy a b c d e 0 x
  simpa using h

/-- Term counting: six terms over three equations force some
equation to have at most two terms and some at least two; two or
three quadratic terms leave four or three affine terms. -/
theorem term_count_pigeonhole {n0 n1 n2 : ℕ}
    (h : n0 + n1 + n2 = 6) :
    (n0 ≤ 2 ∨ n1 ≤ 2 ∨ n2 ≤ 2) ∧ (2 ≤ n0 ∨ 2 ≤ n1 ∨ 2 ≤ n2) := by
  omega

theorem quadratic_affine_split {q r : ℕ} (h : q + r = 6)
    (hq : q = 2 ∨ q = 3) : r = 4 ∨ r = 3 := by
  omega

/-- Monomial slots: ten monomials of degree at most two in three
variables, six of them quadratic, thirty slots over three
equations. -/
theorem monomial_slots :
    Nat.choose (3 + 2) 2 = 10 ∧ Nat.choose (3 + 2 - 1) 2 = 6 ∧
    3 * 10 = 30 := by
  decide

/-- Boundary criterion shadow: a negative monomial term that
contains the equation's own variable vanishes on that face, so
it cannot by itself push the system out of the positive orthant. -/
theorem negative_term_vanishes_on_face {k x y z : ℝ}
    (hx : x = 0) : k * (x * y) = 0 ∧ k * (x * z) = 0 ∧
    k * (x * x) = 0 ∧ k * x = 0 := by
  simp [hx]

/-- Chaos-definition audit (own predicates): sensitive dependence
on initial conditions for a flow `Φ`. -/
def SensitiveDependence (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ x, ∃ y, dist y x < ε ∧
    ∃ t ≥ 0, δ < dist (Φ t y) (Φ t x)

/-- Devaney-style chaos adds dense periodic points to sensitivity;
the formal target matters and neither predicate alone settles
the posed problem. -/
def DevaneyChaos (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  SensitiveDependence Φ ∧
    (∀ x, ∀ ε > 0, ∃ y, dist y x < ε ∧ ∃ T > 0, Φ T y = y)

theorem devaney_implies_sensitive
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (h : DevaneyChaos Φ) : SensitiveDependence Φ := h.1

/-- A positive Lyapunov exponent is yet another formal target:
recorded here only as an existential predicate on a real number
attached to the flow, with no implication to or from the two
predicates above claimed. -/
def PositiveLyapunov (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ x, ∃ y, y ≠ x ∧
    ∀ t ≥ 0, dist (Φ t y) (Φ t x) ≤ Real.exp (lam * t) * dist y x

theorem positive_lyapunov_exponent_pos
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (h : PositiveLyapunov Φ) : ∃ lam : ℝ, 0 < lam := by
  obtain ⟨lam, hlam, _⟩ := h
  exact ⟨lam, hlam⟩

/-- Scale arithmetic for the search window. -/
theorem scale_window : 2 * 4000 = 8000 ∧ 6000 * 10 = 60000 := by
  decide

theorem main_subcase :
    (∀ a b c d e f : ℝ, field6 a b c d e f 0 = 0) ∧
    Nat.choose (3 + 2) 2 = 10 :=
  ⟨fun a b c d e f => field6_zero a b c d e f, by decide⟩

#print axioms field6_zero
#print axioms field6_boundary_nonneg
#print axioms field6_axis0
#print axioms field6_axis1
#print axioms field6_axis2
#print axioms field6_energy
#print axioms field6_equilibrium_energy
#print axioms field6_unique_equilibrium
#print axioms field6_unique_equilibrium_pos
#print axioms energy_deriv
#print axioms energy_decay_bound
#print axioms volume_factor_deriv
#print axioms volume_factor_lt_one
#print axioms field6_two_quadratic_energy
#print axioms term_count_pigeonhole
#print axioms quadratic_affine_split
#print axioms monomial_slots
#print axioms negative_term_vanishes_on_face
#print axioms devaney_implies_sensitive
#print axioms positive_lyapunov_exponent_pos
#print axioms scale_window
#print axioms main_subcase

end SixTermsSubcases
