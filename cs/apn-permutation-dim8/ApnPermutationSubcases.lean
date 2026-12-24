import Mathlib.Tactic

/-!
# apn-permutation-dim8 — subcases (explicitly non-progress)

The posed target is the big APN problem in dimension 8: does a
bijective almost perfect nonlinear map `F₂⁸ → F₂⁸` exist, i.e. an
8-bit S-box of differential uniformity 2?  Nothing here settles
that question; every even dimension at least 8 remains open.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  We work over a finite additive commutative group
`α` of exponent two (`y + y = 0` for all `y`, as in `F₂⁸`), with
derivative `deriv F a x = F x + F (x + a)`.

Proved here, explicitly non-progress:
* derivatives are constant on each pair `{x, x + a}`
  (`deriv_add_self`);
* for an APN map, every value taken by a nonzero-direction
  derivative is taken exactly twice (`card_fiber_eq_two`);
* hence the image of such a derivative has exactly half the
  elements of `α` (`two_mul_card_image_deriv`);
* if `F` is also injective, no nonzero-direction derivative
  takes the value `0` (`deriv_ne_zero_of_injective`), so for an
  APN permutation exactly half the values `b` have two
  solutions and the other half, including `0`, have none
  (`main_subcase`);
* there is no APN permutation of `ZMod 2 × ZMod 2`
  (`no_apn_perm_dim_two`, kernel `decide` over all 256 maps),
  while the identity on `ZMod 2` is an APN permutation
  (`apn_id_zmod_two`).
-/

namespace ApnPermutationSubcases

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

/-- The derivative of `F` in direction `a` at `x`. -/
def deriv (F : α → α) (a x : α) : α := F x + F (x + a)

/-- `F` is almost perfect nonlinear: every equation
`F x + F (x + a) = b` with `a ≠ 0` has at most two solutions. -/
def IsAPN (F : α → α) : Prop :=
  ∀ a : α, a ≠ 0 → ∀ b : α,
    (Finset.univ.filter (fun x => deriv F a x = b)).card ≤ 2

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

theorem two_mul_card_image_deriv (h2 : ∀ y : α, y + y = 0) {F : α → α}
    (hF : IsAPN F) {a : α} (ha : a ≠ 0) :
    2 * (Finset.univ.image (deriv F a)).card = Fintype.card α := by
  have hsum : (Finset.univ : Finset α).card =
      ∑ b ∈ Finset.univ.image (deriv F a),
        (Finset.univ.filter (fun x => deriv F a x = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ =>
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun b hb => card_fiber_eq_two h2 hF ha hb)]
  simp [Finset.sum_const, mul_comm]

omit [Fintype α] [DecidableEq α] in
theorem deriv_ne_zero_of_injective (h2 : ∀ y : α, y + y = 0) {F : α → α}
    (hF : Function.Injective F) {a : α} (ha : a ≠ 0) (x : α) :
    deriv F a x ≠ 0 := by
  intro h
  unfold deriv at h
  have heq : F (x + a) = F x := by
    have := congrArg (· + F x) h
    simp only [zero_add] at this
    rw [add_assoc, add_comm (F (x + a)) (F x), ← add_assoc, h2 (F x),
      zero_add] at this
    exact this
  have hxa : x + a = x := hF heq
  apply ha
  have : x + a = x + 0 := by rw [add_zero]; exact hxa
  exact add_left_cancel this

/-- Combined form: an APN permutation's nonzero-direction
derivative takes exactly half the values, each exactly twice,
and never takes the value `0`. -/
theorem main_subcase (h2 : ∀ y : α, y + y = 0) {F : α → α}
    (hF : IsAPN F) (hinj : Function.Injective F) {a : α} (ha : a ≠ 0) :
    2 * (Finset.univ.image (deriv F a)).card = Fintype.card α ∧
    (∀ b ∈ Finset.univ.image (deriv F a),
      (Finset.univ.filter (fun x => deriv F a x = b)).card = 2) ∧
    (0 : α) ∉ Finset.univ.image (deriv F a) := by
  refine ⟨two_mul_card_image_deriv h2 hF ha,
    fun b hb => card_fiber_eq_two h2 hF ha hb, ?_⟩
  intro h0
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h0
  exact deriv_ne_zero_of_injective h2 hinj ha x hx

theorem no_apn_perm_dim_two :
    ∀ F : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2,
      ¬ (IsAPN F ∧ Function.Bijective F) := by
  unfold IsAPN Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem apn_id_zmod_two : IsAPN (id : ZMod 2 → ZMod 2) ∧
    Function.Bijective (id : ZMod 2 → ZMod 2) := by
  constructor
  · intro a ha b
    fin_cases a <;> simp_all [deriv] <;> fin_cases b <;> decide
  · exact Function.bijective_id

end ApnPermutationSubcases

#print axioms ApnPermutationSubcases.deriv_add_self
#print axioms ApnPermutationSubcases.card_fiber_eq_two
#print axioms ApnPermutationSubcases.two_mul_card_image_deriv
#print axioms ApnPermutationSubcases.deriv_ne_zero_of_injective
#print axioms ApnPermutationSubcases.main_subcase
#print axioms ApnPermutationSubcases.no_apn_perm_dim_two
#print axioms ApnPermutationSubcases.apn_id_zmod_two
