import Mathlib.Tactic

/-!
# e-track-number-planar — subcases (explicitly non-progress)

The posed target is the maximum track number of planar graphs
(known: some planar graph needs 8 tracks, every planar graph
has at most 180; an answer is a planar graph needing at least
9, or an upper bound of 179).  Nothing here touches planarity
or that gap.

This file uses its own explicit definitions below (vertices
`Fin n`, adjacency a relation, a layout a track assignment
with a position key injective on each track) and is **not**
claimed as a proof of the posed target.

Genuine attempt (side probes, not formalised; see the evidence
README): exact track numbers by backtracking — C₇ 3, K₅ 5,
wheel on 9 vertices 4, octahedron 5, cube 4, icosahedron 6,
random stacked triangulations (planar 3-trees) on 10–14
vertices 5; annealing found 6-track layouts of random stacked
triangulations up to 24 vertices and 7-track layouts at 30
vertices in one seed.  No planar graph needing 9 tracks and
no general upper-bound route was found.

Proved here, explicitly non-progress:
* singleton tracks give every graph an `n`-track layout
  (`layout_singleton`);
* a layout is a proper colouring (`proper_of_layout`), and a
  clique forces the track assignment to be injective, hence
  at least `n` tracks (`clique_le`);
* the complete graph therefore has track number exactly `n`
  in the sense of the two bounds (`complete_exact`);
* layouts restrict to subgraphs (`layout_mono`);
* an edgeless graph has a 1-track layout (`layout_edgeless`).
-/

namespace TrackSubcases

/-- A `k`-track layout: `track` assigns each vertex a track,
`pos` is a position key, injective on each track; adjacent
vertices lie on different tracks, and edges between the same
pair of tracks do not cross. -/
def IsLayout {n k : ℕ} (adj : Fin n → Fin n → Prop)
    (track : Fin n → Fin k) (pos : Fin n → ℕ) : Prop :=
  (∀ a b, adj a b → track a ≠ track b) ∧
  (∀ a b, track a = track b → pos a = pos b → a = b) ∧
  (∀ a b c d, adj a b → adj c d →
    track a = track c → track b = track d → track a ≠ track b →
    ¬ (pos a < pos c ∧ pos d < pos b))

/-- Singleton tracks: every graph on `n` vertices (with no
loops) has an `n`-track layout. -/
theorem layout_singleton {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hloop : ∀ a, ¬ adj a a) :
    IsLayout adj id (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab h
    have hab' : a = b := h
    subst hab'
    exact hloop a hab
  · intro a b h _
    exact h
  · intro a b c d _ _ _ _ _ hcross
    exact absurd hcross.1 (by simp)

/-- A layout is in particular a proper colouring. -/
theorem proper_of_layout {n k : ℕ} {adj : Fin n → Fin n → Prop}
    {track : Fin n → Fin k} {pos : Fin n → ℕ}
    (h : IsLayout adj track pos) :
    ∀ a b, adj a b → track a ≠ track b :=
  h.1

/-- If every two distinct vertices are adjacent, any layout
uses at least `n` tracks. -/
theorem clique_le {n k : ℕ} {adj : Fin n → Fin n → Prop}
    {track : Fin n → Fin k} {pos : Fin n → ℕ}
    (h : IsLayout adj track pos)
    (hclique : ∀ a b, a ≠ b → adj a b) :
    n ≤ k := by
  have hinj : Function.Injective track := by
    intro a b hab
    by_contra hne
    exact h.1 a b (hclique a b hne) hab
  have := Fintype.card_le_of_injective track hinj
  simpa using this

/-- The complete graph needs exactly `n` tracks: `n` suffice
(singleton tracks) and fewer do not. -/
theorem complete_exact {n : ℕ} :
    IsLayout (fun a b : Fin n => a ≠ b) id (fun _ => 0) ∧
    ∀ {k : ℕ} {track : Fin n → Fin k} {pos : Fin n → ℕ},
      IsLayout (fun a b : Fin n => a ≠ b) track pos → n ≤ k := by
  refine ⟨layout_singleton _ (fun a h => h rfl), ?_⟩
  intro k track pos h
  exact clique_le h (fun a b hab => hab)

/-- Layouts restrict to subgraphs: fewer edges, same layout. -/
theorem layout_mono {n k : ℕ} {adj adj' : Fin n → Fin n → Prop}
    {track : Fin n → Fin k} {pos : Fin n → ℕ}
    (h : IsLayout adj track pos)
    (hsub : ∀ a b, adj' a b → adj a b) :
    IsLayout adj' track pos := by
  refine ⟨fun a b hab => h.1 a b (hsub a b hab), h.2.1, ?_⟩
  intro a b c d hab hcd h1 h2 hne
  exact h.2.2 a b c d (hsub a b hab) (hsub c d hcd) h1 h2 hne

/-- An edgeless graph has a 1-track layout. -/
theorem layout_edgeless {n : ℕ} :
    IsLayout (fun _ _ : Fin n => False) (fun _ => (0 : Fin 1)) Fin.val := by
  refine ⟨fun a b hab => hab.elim, ?_, fun a b c d hab => hab.elim⟩
  intro a b _ hpos
  exact Fin.ext hpos

/-- Combined subcase statement. -/
theorem main_subcase {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hloop : ∀ a, ¬ adj a a) :
    IsLayout adj id (fun _ => 0) ∧
    (∀ {k : ℕ} {track : Fin n → Fin k} {pos : Fin n → ℕ},
      IsLayout adj track pos →
      (∀ a b, a ≠ b → adj a b) → n ≤ k) :=
  ⟨layout_singleton adj hloop,
   fun h hclique => clique_le h hclique⟩

#print axioms layout_singleton
#print axioms proper_of_layout
#print axioms clique_le
#print axioms complete_exact
#print axioms layout_mono
#print axioms layout_edgeless
#print axioms main_subcase

end TrackSubcases
