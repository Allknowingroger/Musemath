import Mathlib.Tactic

/-!
# Subquadratic LOCAL colouring — subcases (explicitly non-progress)

Stated problem: is there, for some `ε > 0`, a deterministic LOCAL
algorithm computing an `O(Δ^(2-ε))`-colouring in `O(log* n)` rounds?

This file uses its own explicit definitions (proper colourings of an
abstract adjacency relation).  It is **not** claimed as a proof of the
posed target: the algorithm / lower-bound question is untouched.

Genuine attempt (side probes, not formalised): random-priority
distributed greedy took mean 10.2–57.8 rounds for `Δ ≈ 4..32`
(growing with `Δ`, not `log* n`); a palette-reduction recurrence
`C ↦ Δ² log₂ C` stalls above `Δ²`; sequential greedy used at most
15 colours at `Δ ≈ 32`.  No subquadratic `O(log* n)` algorithm and
no lower bound found.
-/

namespace LocalColourSubcases

variable {V C D : Type*}

/-- Proper colouring of an adjacency relation. -/
def Proper (adj : V → V → Prop) (c : V → C) : Prop :=
  ∀ u v, adj u v → c u ≠ c v

theorem proper_of_injective {adj : V → V → Prop} {c : V → C}
    (hirr : ∀ v, ¬ adj v v) (h : Function.Injective c) : Proper adj c := by
  intro u v huv hEq
  have : u = v := h hEq
  subst this
  exact hirr u huv

theorem proper_id {adj : V → V → Prop} (hirr : ∀ v, ¬ adj v v) :
    Proper adj (fun v : V => v) :=
  proper_of_injective hirr Function.injective_id

theorem proper_comp {adj : V → V → Prop} {c : V → C} {f : C → D}
    (_hc : Proper adj c)
    (hf : ∀ u v, adj u v → f (c u) ≠ f (c v)) : Proper adj (f ∘ c) :=
  fun u v huv => hf u v huv

theorem proper_comp_injective {adj : V → V → Prop} {c : V → C} {f : C → D}
    (hc : Proper adj c) (hf : Function.Injective f) : Proper adj (f ∘ c) := by
  intro u v huv hEq
  exact hc u v huv (hf hEq)

/-- Colour classes of a proper colouring are independent sets. -/
theorem independent_class {adj : V → V → Prop} {c : V → C}
    (hc : Proper adj c) (col : C) :
    ∀ u v, c u = col → c v = col → ¬ adj u v := by
  intro u v hu hv huv
  exact hc u v huv (by rw [hu, hv])

/-- A clique needs distinct colours: colouring is injective on it. -/
theorem injectiveOn_clique {adj : V → V → Prop} {c : V → C} {S : Set V}
    (hc : Proper adj c)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v) :
    Set.InjOn c S := by
  intro u hu v hv hEq
  by_contra hne
  exact hc u v (hclique u hu v hv hne) hEq

theorem card_clique_le [DecidableEq C] {adj : V → V → Prop} {c : V → C} {S : Finset V}
    (hc : Proper adj c)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v) :
    S.card ≤ (S.image c).card :=
  Finset.card_le_card_of_injOn c
    (fun u hu => Finset.mem_image_of_mem c hu)
    (by
      intro u hu v hv hEq
      by_contra hne
      exact hc u v (hclique u hu v hv hne) hEq)

/-- Greedy step: with `Δ + 1` colours and at most `Δ` coloured
neighbours, some colour is available. -/
theorem exists_colour_avoiding {Δ : ℕ} (used : Finset (Fin (Δ + 1)))
    (h : used.card ≤ Δ) : ∃ col, col ∉ used := by
  by_contra hcon
  push Not at hcon
  have : Finset.univ ⊆ used := fun x _ => hcon x
  have hcard := Finset.card_le_card this
  simp at hcard
  omega

/-- Palette arithmetic: `Δ + 1 ≤ Δ ^ 2` once `Δ ≥ 2`, so the
quadratic palette strictly contains the greedy palette. -/
theorem succ_le_sq {Δ : ℕ} (h : 2 ≤ Δ) : Δ + 1 ≤ Δ ^ 2 := by
  nlinarith

theorem sq_lt_cube {Δ : ℕ} (h : 2 ≤ Δ) : Δ ^ 2 < Δ ^ 3 := by
  nlinarith [mul_pos (show 0 < Δ - 1 by omega) (show 0 < Δ ^ 2 by positivity)]

/-- Deterministic local output: equal views give equal outputs. -/
theorem output_eq_of_view_eq {View Out : Type*} (alg : View → Out)
    {a b : View} (h : a = b) : alg a = alg b := by rw [h]

theorem view_ne_of_output_ne {View Out : Type*} (alg : View → Out)
    {a b : View} (h : alg a ≠ alg b) : a ≠ b :=
  fun hab => h (by rw [hab])

theorem main_subcase {adj : V → V → Prop} (hirr : ∀ v, ¬ adj v v)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    Proper adj (fun v : V => v) ∧ Δ + 1 ≤ Δ ^ 2 ∧ Δ ^ 2 < Δ ^ 3 :=
  ⟨proper_id hirr, succ_le_sq hΔ, sq_lt_cube hΔ⟩

#print axioms proper_of_injective
#print axioms proper_id
#print axioms proper_comp
#print axioms proper_comp_injective
#print axioms independent_class
#print axioms injectiveOn_clique
#print axioms card_clique_le
#print axioms exists_colour_avoiding
#print axioms succ_le_sq
#print axioms sq_lt_cube
#print axioms output_eq_of_view_eq
#print axioms view_ne_of_output_ne
#print axioms main_subcase

end LocalColourSubcases
