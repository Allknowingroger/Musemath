import Mathlib.Tactic

/-!
# crooked-nonquadratic — subcases (explicitly non-progress)

The posed target asks whether a crooked function
`F : F₂ⁿ → F₂ⁿ` (every nonzero-direction derivative image is an
affine hyperplane) must be quadratic.  Nothing here settles that
question in general.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  We work over a finite additive commutative group
`α` of exponent two (`y + y = 0` for all `y`, as in `F₂ⁿ`), with
derivative `deriv F a x = F x + F (x + a)`.  Crookedness is
stated as: for every nonzero `a` there is a nonzero additive
functional `φ : α →+ ZMod 2` and a constant `c` such that the
derivative image is exactly the coset `{y | φ y = c}`.
Quadratic means the second derivative
`F x + F (x+a) + F (x+b) + F (x+a+b)` is independent of `x`.

Proved here, explicitly non-progress:

* the derivative is periodic with period `a`
  (`deriv_add_self`);
* crookedness is unchanged by adding a constant to the output
  (`crooked_add_const`) or translating the input
  (`crooked_comp_add_const`);
* if `F` is injective and crooked, every derivative coset is
  the one not through the origin: `c = 1`
  (`crooked_injective_coset_eq_one`);
* no affine map is crooked when `|α| ≥ 4`
  (`not_crooked_affine`), and more generally no derivative of a
  crooked map is constant then (`deriv_not_const_of_crooked`);
* in dimension two `(x, y) ↦ (x * y, x)` is a quadratic
  crooked example in the concrete image-cardinality/
  affine-closure sense `CrookedTwo` (`example_two_crooked`,
  `example_two_quadratic`).
-/

namespace CrookedSubcases

variable {α : Type*} [AddCommGroup α]

/-- The derivative of `F` in direction `a` at `x`. -/
def deriv (F : α → α) (a x : α) : α := F x + F (x + a)

/-- `F` is crooked: every nonzero-direction derivative image is
exactly an affine hyperplane coset `{y | φ y = c}` for some
nonzero additive functional `φ`. -/
def IsCrooked (F : α → α) : Prop :=
  ∀ a : α, a ≠ 0 → ∃ (φ : α →+ ZMod 2) (c : ZMod 2), φ ≠ 0 ∧
    (∀ x, φ (deriv F a x) = c) ∧
    (∀ y, φ y = c → ∃ x, deriv F a x = y)

/-- `F` is quadratic: its second derivative is independent of
the base point. -/
def IsQuadratic (F : α → α) : Prop :=
  ∀ a b x y : α,
    F x + F (x + a) + F (x + b) + F (x + a + b) =
    F y + F (y + a) + F (y + b) + F (y + a + b)

/-- The derivative is periodic with period `a`. -/
theorem deriv_add_self (hexp : ∀ y : α, y + y = 0) (F : α → α) (a x : α) :
    deriv F a (x + a) = deriv F a x := by
  unfold deriv
  have h : x + a + a = x := by
    rw [add_assoc, hexp a, add_zero]
  rw [h, add_comm]

/-- Adding a constant to the output does not change
crookedness (the derivative is unchanged). -/
theorem crooked_add_const (hexp : ∀ y : α, y + y = 0) (F : α → α) (c : α) :
    IsCrooked (fun x => F x + c) ↔ IsCrooked F := by
  have hderiv : ∀ a x, deriv (fun x => F x + c) a x = deriv F a x := by
    intro a x
    unfold deriv
    have : F x + c + (F (x + a) + c) = F x + F (x + a) + (c + c) := by abel
    rw [this, hexp c, add_zero]
  constructor <;> intro h a ha
  · obtain ⟨φ, d, hφ, h1, h2⟩ := h a ha
    exact ⟨φ, d, hφ, fun x => by rw [← hderiv]; exact h1 x,
      fun y hy => by obtain ⟨x, hx⟩ := h2 y hy; exact ⟨x, by rw [hderiv] at hx; exact hx⟩⟩
  · obtain ⟨φ, d, hφ, h1, h2⟩ := h a ha
    exact ⟨φ, d, hφ, fun x => by rw [hderiv]; exact h1 x,
      fun y hy => by obtain ⟨x, hx⟩ := h2 y hy; exact ⟨x, by rw [hderiv]; exact hx⟩⟩

/-- Translating the input does not change crookedness. -/
theorem crooked_comp_add_const (hexp : ∀ y : α, y + y = 0) (F : α → α) (t : α) :
    IsCrooked (fun x => F (x + t)) ↔ IsCrooked F := by
  have hderiv : ∀ a x, deriv (fun x => F (x + t)) a x = deriv F a (x + t) := by
    intro a x
    unfold deriv
    show F (x + t) + F (x + a + t) = F (x + t) + F (x + t + a)
    rw [show x + a + t = x + t + a from by abel]
  constructor <;> intro h a ha
  · obtain ⟨φ, d, hφ, h1, h2⟩ := h a ha
    refine ⟨φ, d, hφ, fun x => ?_, fun y hy => ?_⟩
    · have h2t : x + t + t = x := by rw [add_assoc, hexp t, add_zero]
      have := h1 (x + t)
      rw [hderiv, h2t] at this
      exact this
    · obtain ⟨x, hx⟩ := h2 y hy
      exact ⟨x + t, by rw [← hderiv]; exact hx⟩
  · obtain ⟨φ, d, hφ, h1, h2⟩ := h a ha
    refine ⟨φ, d, hφ, fun x => ?_, fun y hy => ?_⟩
    · rw [hderiv]; exact h1 (x + t)
    · obtain ⟨x, hx⟩ := h2 y hy
      refine ⟨x + t, ?_⟩
      rw [hderiv]
      have h2t : x + t + t = x := by rw [add_assoc, hexp t, add_zero]
      rw [h2t]; exact hx

/-- If `F` is injective and crooked, every derivative coset is
the one not through the origin. -/
theorem crooked_injective_coset_eq_one (hexp : ∀ y : α, y + y = 0) {F : α → α}
    (hinj : Function.Injective F) (hcrooked : IsCrooked F)
    {a : α} (ha : a ≠ 0) :
    ∃ φ : α →+ ZMod 2, φ ≠ 0 ∧ (∀ x, φ (deriv F a x) = 1) ∧
      (∀ y, φ y = 1 → ∃ x, deriv F a x = y) := by
  obtain ⟨φ, c, hφ, h1, h2⟩ := hcrooked a ha
  have hc : c = 1 := by
    by_contra hc
    have hc0 : c = 0 := by
      fin_cases c
      · rfl
      · exact absurd rfl hc
    obtain ⟨x₀, hx₀⟩ := h2 0 (by rw [map_zero, hc0])
    unfold deriv at hx₀
    have hne : x₀ ≠ x₀ + a := by
      intro he
      apply ha
      have h := congrArg (fun z => x₀ + z) he
      rw [hexp x₀, ← add_assoc, hexp x₀, zero_add] at h
      exact h.symm
    apply hne
    apply hinj
    have h := congrArg (fun z => z + F (x₀ + a)) hx₀
    rw [add_assoc, hexp (F (x₀ + a)), add_zero, zero_add] at h
    exact h
  exact ⟨φ, hφ, fun x => by rw [h1 x, hc],
    fun y hy => h2 y (by rw [hc]; exact hy)⟩

variable [Fintype α]

/-- A nonzero functional on a group with at least four elements
has a nonzero kernel element. -/
theorem exists_ne_zero_mem_ker (hexp : ∀ y : α, y + y = 0) (hcard : 4 ≤ Fintype.card α)
    {φ : α →+ ZMod 2} (_hφ : φ ≠ 0) :
    ∃ k : α, k ≠ 0 ∧ φ k = 0 := by
  have hnotinj : ¬ Function.Injective φ := by
    intro hinj
    have hle := Fintype.card_le_of_injective φ hinj
    simp at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, v, huv, hne⟩ := hnotinj
  refine ⟨u + v, ?_, ?_⟩
  · intro h
    apply hne
    have := congrArg (fun z => z + v) h
    rw [add_assoc, hexp v, add_zero, zero_add] at this
    exact this
  · rw [map_add, huv]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- No derivative of a crooked map is constant when
`|α| ≥ 4`: the coset has at least two elements. -/
theorem deriv_not_const_of_crooked (hexp : ∀ y : α, y + y = 0) (hcard : 4 ≤ Fintype.card α)
    {F : α → α} (hcrooked : IsCrooked F) {a : α} (ha : a ≠ 0)
    (d : α) : ¬ ∀ x, deriv F a x = d := by
  intro hconst
  obtain ⟨φ, c, hφ, h1, h2⟩ := hcrooked a ha
  obtain ⟨k, hk0, hkφ⟩ := exists_ne_zero_mem_ker hexp hcard hφ
  have hφd : φ d = c := by
    have := h1 0
    rw [hconst 0] at this
    exact this
  obtain ⟨x, hx⟩ := h2 (d + k) (by rw [map_add, hφd, hkφ, add_zero])
  rw [hconst x] at hx
  apply hk0
  apply add_left_cancel (a := d)
  rw [add_zero]
  exact hx.symm

/-- No affine map is crooked when `|α| ≥ 4`. -/
theorem not_crooked_affine (hexp : ∀ y : α, y + y = 0) (hcard : 4 ≤ Fintype.card α)
    (L : α →+ α) (c : α) :
    ¬ IsCrooked (fun x => L x + c) := by
  intro hcrooked
  have hex : ∃ a : α, a ≠ 0 := by
    by_contra h
    push Not at h
    have : Fintype.card α ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro u v
      rw [h u, h v]
    omega
  obtain ⟨a, ha⟩ := hex
  apply deriv_not_const_of_crooked hexp hcard hcrooked ha (L a)
  intro x
  unfold deriv
  show L x + c + (L (x + a) + c) = L a
  rw [map_add]
  have : L x + c + (L x + L a + c) = L a + (L x + L x) + (c + c) := by abel
  rw [this, hexp (L x), hexp c, add_zero, add_zero]

/-- Concrete crookedness in dimension two: derivative image has
two elements and is closed under `y + z + w`. -/
def CrookedTwo (F : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) : Prop :=
  ∀ a ∈ Finset.univ \ {0},
    (Finset.univ.image (deriv F a)).card = 2 ∧
    ∀ y ∈ Finset.univ.image (deriv F a),
    ∀ z ∈ Finset.univ.image (deriv F a),
    ∀ w ∈ Finset.univ.image (deriv F a),
      y + z + w ∈ Finset.univ.image (deriv F a)

instance : DecidablePred CrookedTwo := fun F => by
  unfold CrookedTwo
  infer_instance

instance : DecidablePred
    (IsQuadratic (α := ZMod 2 × ZMod 2)) := fun F => by
  unfold IsQuadratic
  infer_instance

/-- The dimension-two example `(x, y) ↦ (x * y, x)` is crooked
in the concrete sense. -/
theorem example_two_crooked :
    CrookedTwo (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) := by
  decide +kernel

/-- The dimension-two example is quadratic. -/
theorem example_two_quadratic :
    IsQuadratic (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) := by
  decide +kernel

/-- Combined subcase statement. -/
theorem main_subcase (hexp : ∀ y : α, y + y = 0) (hcard : 4 ≤ Fintype.card α) :
    (∀ (F : α → α) (c : α), IsCrooked (fun x => F x + c) ↔ IsCrooked F) ∧
    (∀ (F : α → α) (t : α), IsCrooked (fun x => F (x + t)) ↔ IsCrooked F) ∧
    (∀ (L : α →+ α) (c : α), ¬ IsCrooked (fun x => L x + c)) ∧
    CrookedTwo (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) ∧
    IsQuadratic (fun p : ZMod 2 × ZMod 2 => (p.1 * p.2, p.1)) :=
  ⟨fun F c => crooked_add_const hexp F c,
   fun F t => crooked_comp_add_const hexp F t,
   fun L c => not_crooked_affine hexp hcard L c,
   example_two_crooked, example_two_quadratic⟩

#print axioms deriv_add_self
#print axioms crooked_add_const
#print axioms crooked_comp_add_const
#print axioms crooked_injective_coset_eq_one
#print axioms exists_ne_zero_mem_ker
#print axioms deriv_not_const_of_crooked
#print axioms not_crooked_affine
#print axioms example_two_crooked
#print axioms example_two_quadratic
#print axioms main_subcase

end CrookedSubcases
