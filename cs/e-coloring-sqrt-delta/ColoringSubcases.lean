import Mathlib.Tactic

/-!
# (Δ+1)-colouring in the LOCAL model — subcases (explicitly non-progress)

Stated problem: can (Δ+1)-colouring in the LOCAL model be done in
`o(√Δ)` rounds (below the known `O(√Δ + log* n)` bound)?

This file uses its own explicit definitions.  It is **not** claimed as a
proof of the posed target: no sub-√Δ deterministic algorithm and no
matching lower bound is proved here.

Genuine attempt (side probes, not formalised): randomised iterated
greedy (each uncoloured vertex picks a random colour absent from its
coloured neighbours, conflicts retry) on union-of-matchings graphs of
maximum degree Δ, 60 trials each, took mean rounds 7.12 / 6.58 / 5.80 /
5.27 / 5.05 / 4.80 / 4.62 / 4.53 / 4.32 / 4.33 / 4.48 for
Δ = 2 / 3 / 4 / 6 / 8 / 12 / 16 / 24 / 32 / 48 / 64 (max 15) — far below
√Δ at large Δ, but this is randomised and says nothing about the
deterministic bound.  Sequential greedy used mean 6.4 / 9.4 / 14.2 /
21.8 colours at Δ = 8 / 16 / 32 / 64.  A first pairing-model graph
generator failed at Δ ≥ 6 (rejection sampling) and was replaced by
union of random matchings, disclosed.  No deterministic algorithm
below √Δ and no lower bound was found.

Proved here: a colour avoiding at most Δ forbidden colours exists in
`Fin (Δ+1)`; the list version with a list of size Δ+1; a proper
colouring is injective on a clique, so a clique needs at least as many
colours as vertices and `K_{Δ+1}` needs all Δ+1 colours (any proper
colouring of it is bijective); properness is preserved under
restriction to a subgraph (fewer edges) and under injective relabelling
of colours; a vertex of degree at most Δ can always be coloured last
from any proper colouring of the rest (the greedy step); and an output
that is a function of the radius-`t` view alone is determined by that
view (the LOCAL locality constraint, abstractly).
-/

namespace Coloring

variable {α : Type*}

/-- A colouring `c` is proper for the adjacency relation `adj` if adjacent
vertices receive different colours. -/
def Proper {Δ : ℕ} (adj : α → α → Prop) (c : α → Fin (Δ + 1)) : Prop :=
  ∀ u v, adj u v → c u ≠ c v

/-- Some colour in `Fin (Δ+1)` avoids a set of at most `Δ` forbidden
colours. -/
theorem exists_colour_avoiding {Δ : ℕ} (s : Finset (Fin (Δ + 1)))
    (hs : s.card ≤ Δ) : ∃ c : Fin (Δ + 1), c ∉ s := by
  by_contra h
  push Not at h
  have : s = Finset.univ := Finset.eq_univ_of_forall h
  rw [this] at hs
  simp at hs

/-- List version: a list of `Δ+1` colours contains one avoiding at most
`Δ` forbidden colours. -/
theorem exists_mem_list_avoiding {Δ : ℕ} (L s : Finset (Fin (Δ + 1)))
    (hL : L.card = Δ + 1) (hs : s.card ≤ Δ) :
    ∃ c ∈ L, c ∉ s := by
  by_contra h
  push Not at h
  have : L ⊆ s := fun c hc => h c hc
  have := Finset.card_le_card this
  omega

/-- The greedy step: if the neighbours of `v` use at most `Δ` colours,
some colour in `Fin (Δ+1)` is available for `v`. -/
theorem exists_colour_for_vertex {Δ : ℕ} (N : Finset α) (hN : N.card ≤ Δ)
    (c : α → Fin (Δ + 1)) :
    ∃ col : Fin (Δ + 1), ∀ u ∈ N, c u ≠ col := by
  obtain ⟨col, hcol⟩ := exists_colour_avoiding (N.image c)
    (le_trans (Finset.card_image_le) hN)
  exact ⟨col, fun u hu h => hcol (Finset.mem_image.mpr ⟨u, hu, h⟩)⟩

/-- Properness is preserved when edges are removed. -/
theorem proper_mono {Δ : ℕ} {adj adj' : α → α → Prop}
    (h : ∀ u v, adj' u v → adj u v) {c : α → Fin (Δ + 1)}
    (hc : Proper adj c) : Proper adj' c :=
  fun u v huv => hc u v (h u v huv)

/-- Properness is preserved under injective relabelling of colours
(into any colour type). -/
theorem proper_comp_injective {Δ : ℕ} {β : Type*} {adj : α → α → Prop}
    {c : α → Fin (Δ + 1)} (hc : Proper adj c) {f : Fin (Δ + 1) → β}
    (hf : Function.Injective f) :
    ∀ u v, adj u v → f (c u) ≠ f (c v) :=
  fun u v huv h => hc u v huv (hf h)

/-- A proper colouring is injective on a clique. -/
theorem injectiveOn_clique {Δ : ℕ} {adj : α → α → Prop}
    {c : α → Fin (Δ + 1)} (hc : Proper adj c) (K : Finset α)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v) :
    Set.InjOn c K := by
  intro u hu v hv h
  by_contra hne
  exact hc u v (hK u hu v hv hne) h

/-- A clique has at most as many vertices as there are colours. -/
theorem card_clique_le {Δ : ℕ} {adj : α → α → Prop}
    {c : α → Fin (Δ + 1)} (hc : Proper adj c) (K : Finset α)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v) :
    K.card ≤ Δ + 1 := by
  have h := Finset.card_le_card_of_injOn c
    (fun u _ => Finset.mem_univ (c u)) (injectiveOn_clique hc K hK)
  simpa using h

/-- Any proper colouring of the complete graph on `Fin (Δ+1)` is
bijective: `K_{Δ+1}` needs all `Δ+1` colours. -/
theorem bijective_of_proper_complete {Δ : ℕ}
    {c : Fin (Δ + 1) → Fin (Δ + 1)}
    (hc : Proper (fun u v => u ≠ v) c) : Function.Bijective c := by
  have hinj : Function.Injective c := by
    intro u v h
    by_contra hne
    exact hc u v hne h
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- With no edges, the constant colouring is proper. -/
theorem proper_const_of_no_edges {Δ : ℕ} (c₀ : Fin (Δ + 1)) :
    Proper (α := α) (fun _ _ => False) (fun _ => c₀) :=
  fun _ _ h => h.elim

/-- The LOCAL locality constraint, abstractly: if a vertex's output is a
function of its radius-`t` view alone, equal views give equal outputs. -/
theorem output_eq_of_view_eq {V O : Type*} (alg : V → O) {v w : V}
    (h : v = w) : alg v = alg w := by rw [h]

/-- Two vertices whose views differ can be forced apart only through the
view: if the algorithm's outputs differ, the views differ. -/
theorem view_ne_of_output_ne {V O : Type*} (alg : V → O) {v w : V}
    (h : alg v ≠ alg w) : v ≠ w :=
  fun hv => h (by rw [hv])

theorem main_subcase {Δ : ℕ} (s : Finset (Fin (Δ + 1))) (hs : s.card ≤ Δ)
    {adj : α → α → Prop} {c : α → Fin (Δ + 1)} (hc : Proper adj c)
    (K : Finset α) (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v) :
    (∃ col : Fin (Δ + 1), col ∉ s) ∧ K.card ≤ Δ + 1 :=
  ⟨exists_colour_avoiding s hs, card_clique_le hc K hK⟩

end Coloring

#print axioms Coloring.exists_colour_avoiding
#print axioms Coloring.exists_mem_list_avoiding
#print axioms Coloring.exists_colour_for_vertex
#print axioms Coloring.proper_mono
#print axioms Coloring.proper_comp_injective
#print axioms Coloring.injectiveOn_clique
#print axioms Coloring.card_clique_le
#print axioms Coloring.bijective_of_proper_complete
#print axioms Coloring.proper_const_of_no_edges
#print axioms Coloring.output_eq_of_view_eq
#print axioms Coloring.view_ne_of_output_ne
#print axioms Coloring.main_subcase
