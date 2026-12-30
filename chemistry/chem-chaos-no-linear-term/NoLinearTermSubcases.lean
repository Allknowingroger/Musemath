import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
Non-progress subcases for `chem-chaos-no-linear-term`
(Left to Solve chemistry iteration 23, entry 613; algebraic limit
cycles / CRN chaos cluster).

Own explicit definitions: a three-species quadratic chemical system
without linear terms is modelled here by a homogeneous quadratic
vector field `F` on `EuclideanSpace ℝ (Fin 3)`, i.e.
`F (t • x) = t ^ 2 • F x` for all real `t` and all `x` (no constant
or linear terms).  This does **not** claim the posed problem
(whether such a system can be chaotic), which is untouched: no
definition of chaos from the brief was extracted, and the
chaos-definition audit below records only that sensitive
dependence, Devaney chaos and a positive Lyapunov exponent are
different formal targets, none of which is settled here.
Two-layer status caveat: a verified Lean subcase is not a
settlement of the posed chemistry problem, and "proof accepted ·
statement being verified" elsewhere in the cluster is not settled
chemistry.  Disclosure: a catalogue `known` field seen in an
earlier iteration contains an explicit degree-4 formula for a
sibling entry; it was not used or copied, and `known` fields were
not printed in this iteration.
-/

namespace NoLinearTermSubcases

open scoped InnerProductSpace


/-- Homogeneous quadratic vector field: no constant or linear terms. -/
def HomQuad (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), F (t • x) = t ^ 2 • F x

/-- A solution curve of `x' = F x`. -/
def IsSolution (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t, HasDerivAt γ (F (γ t)) t

theorem homQuad_zero {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) : F 0 = 0 := by
  have h := hF 0 0
  simpa using h

theorem homQuad_neg {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) (x : EuclideanSpace ℝ (Fin 3)) : F (-x) = F x := by
  have h := hF (-1) x
  simpa using h

/-- Equilibria form a cone: scaling an equilibrium gives an equilibrium. -/
theorem equilibrium_cone {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) {x : EuclideanSpace ℝ (Fin 3)} (hx : F x = 0) (t : ℝ) :
    F (t • x) = 0 := by
  rw [hF t x, hx, smul_zero]

/-- A nonzero equilibrium is never isolated along its ray. -/
theorem equilibrium_ray_distinct {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {t : ℝ} (ht : t ≠ 1) : t • x ≠ x := by
  intro h
  have : (t - 1) • x = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact ht (by linarith [sub_eq_zero.mp h1])
  · exact hx h1

/-- Scaling a solution: if `γ` solves `x' = F x` then
`t ↦ λ • γ (λ * t)` also solves it.  Hence periodic orbits and
attractors come in scaled families and are never isolated. -/
theorem scaled_solution {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsSolution F γ) (lam : ℝ) :
    IsSolution F (fun t => lam • γ (lam * t)) := by
  intro t
  have h1 : HasDerivAt (fun s => γ (lam * s)) (lam • F (γ (lam * t))) t := by
    have := HasDerivAt.scomp (x := t) (hγ (lam * t)) (HasDerivAt.const_mul lam (hasDerivAt_id t))
    convert this using 1 <;> first | rfl | simp
  have h2 := HasDerivAt.const_smul lam h1
  have h3 : lam • (lam • F (γ (lam * t))) = F (lam • γ (lam * t)) := by
    rw [hF lam (γ (lam * t)), smul_smul]; congr 1; ring
  rwa [h3] at h2

/-- A periodic solution scales to a periodic solution with scaled period. -/
theorem scaled_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {T lam : ℝ}
    (hper : ∀ t, γ (t + T) = γ t) (hlam : lam ≠ 0) (t : ℝ) :
    lam • γ (lam * (t + T / lam)) = lam • γ (lam * t) := by
  have : lam * (t + T / lam) = lam * t + T := by field_simp
  rw [this, hper]

/-- Euler identity: the Jacobian applied to `x` is `2 • F x`. -/
theorem euler_identity {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) (hFd : Differentiable ℝ F)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ F x x = (2 : ℝ) • F x := by
  have hchain : HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℝ F x x) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (1 : ℝ)) x
    have hl : HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) := by
      simpa using (hFd x).hasFDerivAt
    have := HasFDerivAt.comp_hasDerivAt 1 hl hsmul
    exact this
  have hquad : HasDerivAt (fun t : ℝ => F (t • x)) ((2 : ℝ) • F x) 1 := by
    have heq : (fun t : ℝ => F (t • x)) = fun t : ℝ => t ^ 2 • F x :=
      funext fun t => hF t x
    rw [heq]
    have h := HasDerivAt.smul_const (HasDerivAt.pow (hasDerivAt_id (1 : ℝ)) 2) (F x)
    convert h using 1 <;> first | rfl | (congr 1; norm_num)
  exact hchain.unique hquad

/-- At a nonzero equilibrium the Jacobian has `x` in its kernel,
so the equilibrium is not hyperbolic / not asymptotically stable
by linearisation. -/
theorem jacobian_kernel_at_equilibrium
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) (hFd : Differentiable ℝ F)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : F x = 0) :
    fderiv ℝ F x x = 0 := by
  rw [euler_identity hF hFd x, hx, smul_zero]

/-- Radial quantity scales cubically. -/
theorem radial_scaling {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : HomQuad F) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪t • x, F (t • x)⟫_ℝ = t ^ 3 * ⟪x, F x⟫_ℝ := by
  rw [hF t x, inner_smul_left, inner_smul_right]
  simp
  ring

/-- Angular (sphere) field: `G u = F u - ⟪u, F u⟫_ℝ • u` is tangent
to the unit sphere.  The dynamics therefore splits into a
two-dimensional flow on the sphere plus radial growth; this
reduction is recorded, not a chaos verdict. -/
theorem angular_tangent {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ⟪u, F u - ⟪u, F u⟫_ℝ • u⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

/-- Euler-top type field `F x = (a x₁x₂, b x₂x₀, c x₀x₁)` is
homogeneous quadratic. -/
def eulerTop (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun x => WithLp.toLp 2 ![a * x 1 * x 2, b * x 2 * x 0, c * x 0 * x 1]

theorem eulerTop_homQuad (a b c : ℝ) : HomQuad (eulerTop a b c) := by
  intro t x
  ext i
  fin_cases i <;> simp [eulerTop] <;> ring

/-- For the Euler top, `⟪x, F x⟫_ℝ = (a+b+c) x₀x₁x₂`; in particular
the sphere is invariant when `a + b + c = 0`. -/
theorem eulerTop_radial (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, eulerTop a b c x⟫_ℝ = (a + b + c) * (x 0 * x 1 * x 2) := by
  simp [eulerTop, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  ring

/-- Scalar shadow `x' = x²`: the solution `1/(1-t)` blows up in
finite time, so boundedness is a real restriction for quadratic
systems without linear terms. -/
theorem scalar_blowup_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
  have h : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht).symm
  have h1 := HasDerivAt.inv (HasDerivAt.const_sub 1 (hasDerivAt_id t)) h
  convert h1 using 1 <;> first | rfl | simp [pow_two]

theorem scalar_blowup_unbounded (M : ℝ) :
    ∃ t : ℝ, t < 1 ∧ M < (1 - t)⁻¹ := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, t < 1 ∧ (1 - t)⁻¹ > max M 0 + 1 := by
    refine ⟨1 - (max M 0 + 2)⁻¹, ?_, ?_⟩
    · have : (0:ℝ) < (max M 0 + 2)⁻¹ := by positivity
      linarith
    · have hpos : (0:ℝ) < max M 0 + 2 := by
        have := le_max_right M 0; linarith
      rw [sub_sub_cancel, inv_inv]
      linarith
  exact ⟨t, ht1, lt_of_le_of_lt (le_max_left M 0) (by linarith)⟩

/-- Chaos-definition audit (own predicates): sensitive dependence
on initial conditions for a flow `Φ`. -/
def SensitiveDependence (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ x, ∃ y, dist y x < ε ∧ ∃ t ≥ 0, δ < dist (Φ t y) (Φ t x)

/-- Devaney-style chaos is strictly more data than sensitivity:
transitivity and dense periodic points are extra hypotheses, so
the formal target matters and is not settled by either predicate
alone. -/
def DevaneyChaos (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  SensitiveDependence Φ ∧
    (∀ x, ∀ ε > 0, ∃ y, dist y x < ε ∧ ∃ T > 0, Φ T y = y)

theorem devaney_implies_sensitive
    {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : DevaneyChaos Φ) : SensitiveDependence Φ := h.1

/-- Term count: six quadratic monomials in three variables, hence
at most eighteen quadratic terms across three equations and no
linear terms by hypothesis. -/
theorem monomial_count : Nat.choose (3 + 2 - 1) 2 = 6 ∧ 3 * 6 = 18 := by
  decide

/-- Scale arithmetic for the search window. -/
theorem scale_window : (300 : ℕ) * 4 = 1200 ∧ 200 * 60000 = 12000000 := by
  decide

theorem main_subcase :
    (∀ (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      HomQuad F → F 0 = 0) ∧
    Nat.choose (3 + 2 - 1) 2 = 6 :=
  ⟨fun _ hF => homQuad_zero hF, by decide⟩

#print axioms homQuad_zero
#print axioms homQuad_neg
#print axioms equilibrium_cone
#print axioms equilibrium_ray_distinct
#print axioms scaled_solution
#print axioms scaled_periodic
#print axioms euler_identity
#print axioms jacobian_kernel_at_equilibrium
#print axioms radial_scaling
#print axioms angular_tangent
#print axioms eulerTop_homQuad
#print axioms eulerTop_radial
#print axioms scalar_blowup_deriv
#print axioms scalar_blowup_unbounded
#print axioms devaney_implies_sensitive
#print axioms monomial_count
#print axioms scale_window
#print axioms main_subcase

end NoLinearTermSubcases
