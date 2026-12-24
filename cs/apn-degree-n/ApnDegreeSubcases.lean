import Mathlib.Tactic

/-!
# apn-degree-n — subcases (explicitly non-progress)

The posed target asks whether an almost perfect nonlinear (APN)
map `F₂ⁿ → F₂ⁿ` can have full algebraic degree `n`.  Nothing here
settles that question in general.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  We work over a finite additive commutative group
`α` of exponent two (`y + y = 0` for all `y`, as in `F₂ⁿ`), with
derivative `deriv F a x = F x + F (x + a)`.

The algebraic degree of `F` is `n` exactly when the top ANF
coefficient is nonzero.  That coefficient is the xor (sum in `α`)
of all values `F x`, which we call `topCoeff F`.  Proved here,
explicitly non-progress:

* for an APN map and any nonzero direction `a`, the top
  coefficient equals the xor of the whole derivative image
  (`topCoeff_eq_sum_image_deriv`); in particular a full-degree
  APN map has every derivative image xoring to the same nonzero
  value;
* adding a constant does not change the top coefficient when
  `α` has even cardinality (`topCoeff_add_const`);
* post-composing with an additive map `L` sends the top
  coefficient to `L (topCoeff F)` (`topCoeff_comp_addMonoidHom`),
  so full degree is preserved by injective additive output maps;
* pre-composing with a bijection does not change the top
  coefficient (`topCoeff_comp_bijective`);
* a bijective map on a group whose elements xor to zero has
  top coefficient zero (`topCoeff_eq_zero_of_bijective`), so an
  APN permutation of `F₂ⁿ`, `n ≥ 2`, cannot have degree `n`
  by this route once the xor of all of `F₂ⁿ` is known to vanish;
* dimension two does have a full-degree APN map:
  `(x, y) ↦ (x * y, x)` on `ZMod 2 × ZMod 2` is APN with top
  coefficient `(1, 0)` (`example_two_apn`,
  `example_two_topCoeff`).
-/

namespace ApnDegreeSubcases

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

/-- The derivative of `F` in direction `a` at `x`. -/
def deriv (F : α → α) (a x : α) : α := F x + F (x + a)

/-- `F` is almost perfect nonlinear: every equation
`F x + F (x + a) = b` with `a ≠ 0` has at most two solutions. -/
def IsAPN (F : α → α) : Prop :=
  ∀ a : α, a ≠ 0 → ∀ b : α,
    (Finset.univ.filter (fun x => deriv F a x = b)).card ≤ 2

/-- The top ANF coefficient of `F`: the xor of all its values.
For `F : F₂ⁿ → F₂ⁿ` this is nonzero exactly when `F` has
algebraic degree `n`. -/
def topCoeff (F : α → α) : α := ∑ x : α, F x

omit [Fintype α] [DecidableEq α] in
theorem deriv_add_self (h2 : ∀ y : α, y + y = 0) (F : α → α) (a x : α) :
    deriv F a (x + a) = deriv F a x := by
  unfold deriv
  have h : x + a + a = x := by
    rw [add_assoc, h2 a, add_zero]
  rw [h, add_comm]

theorem card_fiber_eq_two (h2 : ∀ y : α, y + y = 0) {F : α → α}
    (hF : IsAPN F) {a : α} (ha : a ≠ 0) {b : α}
    (hb : b ∈ Finset.univ.image (deriv F a)) :
    (Finset.univ.filter (fun x => deriv F a x = b)).card = 2 := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hb
  have hsub : ({x, x + a} : Finset α) ⊆
      Finset.univ.filter (fun y => deriv F a y = b) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ y, ?_⟩
    rcases hy with rfl | rfl
    · exact hx
    · rw [deriv_add_self h2]; exact hx
  have hpair : ({x, x + a} : Finset α).card = 2 := by
    rw [Finset.card_pair]
    intro h
    apply ha
    have : x + a = x + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  have hle := hF a ha b
  have hge := Finset.card_le_card hsub
  omega

/-- The top coefficient of an APN map is the xor of any one
nonzero-direction derivative image.  Hence a full-degree APN
map has every derivative image xoring to the same nonzero
value. -/
theorem topCoeff_eq_sum_image_deriv (h2 : ∀ y : α, y + y = 0)
    {F : α → α} (hF : IsAPN F) {a : α} (ha : a ≠ 0) :
    topCoeff F = ∑ b ∈ Finset.univ.image (deriv F a), b := by
  unfold topCoeff
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := deriv F a) (t := Finset.univ.image (deriv F a))
    (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hb
  have hsub : ({x, x + a} : Finset α) ⊆
      Finset.univ.filter (fun y => deriv F a y = b) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ y, ?_⟩
    rcases hy with rfl | rfl
    · exact hx
    · rw [deriv_add_self h2]; exact hx
  have hpair : ({x, x + a} : Finset α).card = 2 := by
    rw [Finset.card_pair]
    intro h
    apply ha
    have : x + a = x + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  have hfiber : Finset.univ.filter (fun y => deriv F a y = b)
      = {x, x + a} :=
    (Finset.eq_of_subset_of_card_le hsub (by
      rw [hpair, card_fiber_eq_two h2 hF ha hb])).symm
  rw [hfiber]
  have hne : x ≠ x + a := by
    intro h
    apply ha
    have : x + a = x + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  rw [Finset.sum_pair hne]
  exact hx

omit [DecidableEq α] in
/-- Adding a constant to the output does not change the top
coefficient when `α` has even cardinality. -/
theorem topCoeff_add_const (h2 : ∀ y : α, y + y = 0) (F : α → α)
    (c : α) (hcard : Even (Fintype.card α)) :
    topCoeff (fun x => F x + c) = topCoeff F := by
  unfold topCoeff
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  obtain ⟨k, hk⟩ := hcard
  have : Fintype.card α • c = 0 := by
    rw [hk, add_nsmul]; exact h2 (k • c)
  rw [this, add_zero]

omit [DecidableEq α] in
/-- Post-composing with an additive map sends the top
coefficient to its image under that map. -/
theorem topCoeff_comp_addMonoidHom (L : α →+ α) (F : α → α) :
    topCoeff (fun x => L (F x)) = L (topCoeff F) := by
  unfold topCoeff
  rw [map_sum]

omit [DecidableEq α] in
/-- Pre-composing with a bijection does not change the top
coefficient. -/
theorem topCoeff_comp_bijective {e : α → α}
    (he : Function.Bijective e) (F : α → α) :
    topCoeff (F ∘ e) = topCoeff F := by
  unfold topCoeff
  exact Fintype.sum_bijective e he (fun x => F (e x)) F (fun x => rfl)

omit [DecidableEq α] in
/-- A bijective map on a group whose elements xor to zero has
top coefficient zero; in particular it cannot have full
algebraic degree. -/
theorem topCoeff_eq_zero_of_bijective {F : α → α}
    (hF : Function.Bijective F) (hsum : (∑ y : α, y) = 0) :
    topCoeff F = 0 := by
  unfold topCoeff
  rw [Fintype.sum_bijective F hF F id (fun x => rfl)]
  exact hsum

/-- Dimension two does have a full-degree APN map:
`(x, y) ↦ (x * y, x)` is APN on `ZMod 2 × ZMod 2`
(kernel `decide` over all directions and values). -/
theorem example_two_apn :
    IsAPN (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) := by
  unfold IsAPN deriv
  decide +kernel

/-- The same map has top coefficient `(1, 0) ≠ 0`, i.e.
algebraic degree two. -/
theorem example_two_topCoeff :
    topCoeff (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) = (1, 0) := by
  decide +kernel

/-- Combined form: the top coefficient of an APN map equals
the xor of every nonzero-direction derivative image, is
unchanged by output constants (even cardinality) and input
bijections, and dimension two attains full degree. -/
theorem main_subcase (h2 : ∀ y : α, y + y = 0) {F : α → α}
    (hF : IsAPN F) (hcard : Even (Fintype.card α)) :
    (∀ a : α, a ≠ 0 →
      topCoeff F = ∑ b ∈ Finset.univ.image (deriv F a), b) ∧
    (∀ c : α, topCoeff (fun x => F x + c) = topCoeff F) ∧
    IsAPN (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) ∧
    topCoeff (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) = (1, 0) :=
  ⟨fun _a ha => topCoeff_eq_sum_image_deriv h2 hF ha,
   fun c => topCoeff_add_const h2 F c hcard,
   example_two_apn, example_two_topCoeff⟩

end ApnDegreeSubcases

#print axioms ApnDegreeSubcases.topCoeff_eq_sum_image_deriv
#print axioms ApnDegreeSubcases.topCoeff_add_const
#print axioms ApnDegreeSubcases.topCoeff_comp_addMonoidHom
#print axioms ApnDegreeSubcases.topCoeff_comp_bijective
#print axioms ApnDegreeSubcases.topCoeff_eq_zero_of_bijective
#print axioms ApnDegreeSubcases.example_two_apn
#print axioms ApnDegreeSubcases.example_two_topCoeff
#print axioms ApnDegreeSubcases.main_subcase
