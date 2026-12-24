import Mathlib.Tactic

/-!
# apn-distance-one — subcases (explicitly non-progress)

The posed target is whether two APN functions
`F₂ⁿ → F₂ⁿ`, `n ≥ 3`, can differ at exactly one input
(equivalently, whether the graph of every APN function is a
maximal Sidon set).  Nothing here settles that question.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target under any
upstream definitions.  The ambient group `α` is an additive
commutative group of exponent two (`x + x = 0` for all `x`),
modelling `F₂ⁿ`.

Proved here, explicitly non-progress:
* the derivative of any function is constant on each pair
  `{x, x + a}` (`deriv_pair`);
* APN (derivative fibres are exactly those pairs) is
  equivalent to the graph being Sidon: pair sums of two
  distinct graph points determine the pair
  (`apn_iff_sidon`);
* a necessary condition for a one-point neighbour of an APN
  function to be APN: for every nonzero shift `a`, the
  shifted derivative value `f p + f (p + a) + d` avoids the
  whole derivative image (`neighbour_avoids_image`);
* consequently the new pair sums created by the changed
  point avoid all pair sums of unchanged points
  (`neighbour_pair_sums_avoid`);
* the identity on `ZMod 2` is APN (`apn_id_zmod_two`), a
  sanity check of the definition in the smallest case.
-/

namespace ApnDistanceOneSubcases

variable {α : Type*} [AddCommGroup α]

/-- Derivative of `f` in direction `a` at `x`. -/
def deriv (f : α → α) (a x : α) : α := f x + f (x + a)

/-- APN in derivative-fibre form: for a nonzero shift, equal
derivative values occur only on the forced pair. -/
def APN (f : α → α) : Prop :=
  ∀ a : α, a ≠ 0 → ∀ x y : α,
    deriv f a x = deriv f a y → y = x ∨ y = x + a

/-- The graph of `f` is Sidon: sums of two distinct graph
points determine the unordered pair. -/
def SidonGraph (f : α → α) : Prop :=
  ∀ x y u v : α, x ≠ y → u ≠ v →
    x + y = u + v → f x + f y = f u + f v →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x)

theorem deriv_pair (h2 : ∀ x : α, x + x = 0) (f : α → α) (a x : α) :
    deriv f a (x + a) = deriv f a x := by
  unfold deriv
  have h : x + a + a = x := by
    rw [add_assoc, h2 a, add_zero]
  rw [h, add_comm]

theorem apn_iff_sidon (h2 : ∀ x : α, x + x = 0) (f : α → α) : APN f ↔ SidonGraph f := by
  have key : ∀ x y : α, x + (x + y) = y := by
    intro x y
    rw [← add_assoc, h2 x, zero_add]
  constructor
  · intro hf x y u v hxy huv hsum hfsum
    have ha : x + y ≠ 0 := by
      intro h
      apply hxy
      have h' : x + y = x + x := by rw [h, h2 x]
      exact (add_left_cancel h').symm
    have hder : deriv f (x + y) x = deriv f (x + y) u := by
      unfold deriv
      rw [key x y, hsum, key u v]
      exact hfsum
    rcases hf (x + y) ha x u hder with h | h
    · left
      refine ⟨h, ?_⟩
      rw [h] at hsum
      exact (add_left_cancel hsum).symm
    · right
      have hu : u = y := by rw [h, key x y]
      refine ⟨hu, ?_⟩
      rw [hu, add_comm y v] at hsum
      exact add_right_cancel hsum.symm
  · intro hf a ha x y hder
    by_cases hyx : y = x
    · exact Or.inl hyx
    right
    have hne : ∀ z : α, z ≠ z + a := by
      intro z h
      apply ha
      have h' : z + 0 = z + a := by rw [add_zero]; exact h
      exact (add_left_cancel h').symm
    have hsum : x + (x + a) = y + (y + a) := by
      rw [key x a, key y a]
    have hfsum : f x + f (x + a) = f y + f (y + a) := hder
    rcases hf x (x + a) y (y + a) (hne x) (hne y) hsum hfsum with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hyx
    · exact h

/-- Necessary condition for a one-point neighbour: if `f`
and its neighbour `g` (changed only at `p`, by `d ≠ 0`) are
both APN, then for every nonzero shift `a` the value
`f p + f (p + a) + d` is outside the derivative image of
`f` in direction `a`. -/
theorem neighbour_avoids_image (h2 : ∀ x : α, x + x = 0) {f g : α → α} {p d : α}
    (_hf : APN f) (hg : APN g) (hd : d ≠ 0)
    (hgp : g p = f p + d)
    (hgoff : ∀ x : α, x ≠ p → g x = f x)
    {a : α} (ha : a ≠ 0) (x : α) :
    deriv f a x ≠ f p + f (p + a) + d := by
  intro hEq
  -- derivative of g at p
  have hpa : p + a ≠ p := by
    intro h
    apply ha
    have h' : p + a = p + 0 := by rw [add_zero]; exact h
    exact add_left_cancel h'
  have hderg_p : deriv g a p = f p + f (p + a) + d := by
    unfold deriv
    rw [hgp, hgoff (p + a) hpa]
    abel
  have hd0 : deriv f a p ≠ f p + f (p + a) + d := by
    intro hEqp
    apply hd
    unfold deriv at hEqp
    have h' : (f p + f (p + a)) + 0 = (f p + f (p + a)) + d := by
      rw [add_zero]; exact hEqp
    exact (add_left_cancel h').symm
  by_cases hxp : x = p
  · rw [hxp] at hEq; exact hd0 hEq
  by_cases hxpa : x = p + a
  · rw [hxpa, deriv_pair h2] at hEq; exact hd0 hEq
  · -- x and x + a are both away from p, so deriv g a x = deriv f a x
    have hxap : x + a ≠ p := by
      intro h
      apply hxpa
      have h' := congrArg (· + a) h
      rw [add_assoc, h2 a, add_zero] at h'
      rw [h', add_comm]
    have hderg_x : deriv g a x = deriv f a x := by
      unfold deriv
      rw [hgoff x hxp, hgoff (x + a) hxap]
    have hEqg : deriv g a p = deriv g a x := by
      rw [hderg_p, hderg_x, hEq]
    rcases hg a ha p x hEqg with h | h
    · exact hxp h
    · exact hxpa h

/-- The new pair sums created by the changed point avoid
pair sums of two unchanged points. -/
theorem neighbour_pair_sums_avoid (h2 : ∀ x : α, x + x = 0) {f g : α → α} {p : α}
    (hg : APN g)
    (hgoff : ∀ x : α, x ≠ p → g x = f x)
    {q r s : α} (hq : q ≠ p) (hr : r ≠ p) (hs : s ≠ p)
    (hrs : r ≠ s) :
    ¬ (p + q = r + s ∧ g p + f q = f r + f s) := by
  rintro ⟨hsum, hfsum⟩
  have hsidon : SidonGraph g := (apn_iff_sidon h2 g).mp hg
  have hpq : p ≠ q := fun h => hq h.symm
  have hfsum' : g p + g q = g r + g s := by
    rw [hgoff q hq, hgoff r hr, hgoff s hs]
    exact hfsum
  rcases hsidon p q r s hpq hrs hsum hfsum' with ⟨h, -⟩ | ⟨-, h⟩
  · exact hr h
  · exact hs h

/-- Sanity check: the identity on `ZMod 2` is APN. -/
theorem apn_id_zmod_two : APN (α := ZMod 2) id := by
  unfold APN deriv
  decide

theorem main_subcase (h2 : ∀ x : α, x + x = 0) {f g : α → α} {p d : α}
    (hf : APN f) (hg : APN g) (hd : d ≠ 0)
    (hgp : g p = f p + d)
    (hgoff : ∀ x : α, x ≠ p → g x = f x) :
    (APN f ↔ SidonGraph f) ∧
    (∀ a : α, a ≠ 0 → ∀ x : α,
      deriv f a x ≠ f p + f (p + a) + d) := by
  refine ⟨apn_iff_sidon h2 f, fun a ha x => ?_⟩
  exact neighbour_avoids_image h2 hf hg hd hgp hgoff ha x

#print axioms deriv_pair
#print axioms apn_iff_sidon
#print axioms neighbour_avoids_image
#print axioms neighbour_pair_sums_avoid
#print axioms apn_id_zmod_two
#print axioms main_subcase

end ApnDistanceOneSubcases
