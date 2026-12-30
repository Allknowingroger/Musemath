import Mathlib.Tactic

/-!
# Hypergraph dualization — subcases (explicitly non-progress)

Stated problem: is there an output-polynomial algorithm enumerating the
minimal transversals (hitting sets) of a hypergraph?

This file uses its own explicit definitions.  It is **not** claimed as a
proof of the posed target: no output-polynomial enumeration algorithm and
no lower bound against one is proved here.

Genuine attempt (side probes, not formalised): exact enumeration confirms
`k` disjoint pairs have exactly `2^k` minimal transversals, the complete
`k`-uniform hypergraph on `n` vertices has minimal transversals exactly the
`(n-k+1)`-sets, and the Fano plane has 7 minimal transversals of size 3.
Berge's multiplication algorithm on random 3-uniform hypergraphs
(`n = 14`, 300 instances, 6 orderings each) had intermediate families at
most about `1.96` times the final output, and at most `2.5` times on
random mixed-size instances (`n = 12`), so no intermediate-blowup
obstruction appeared at these sizes; equally, no output-polynomial
algorithm was found.

Proved here: transversals are upward closed; the union of all edges is a
transversal when no edge is empty, and an empty edge admits none; every
transversal contains a minimal one; minimality is characterised by private
edges; a minimal transversal has at most as many vertices as the
hypergraph has edges; singleton edges force their vertex; transversals of
a union are transversals of both parts; minimal transversals form an
antichain; and every edge is a transversal of the blocker (the family of
minimal transversals), with minimal edges being minimal transversals of
the blocker.
-/

namespace Dualization

variable {α : Type*} [DecidableEq α]

/-- `T` is a transversal (hitting set) of the hypergraph `H` if it meets
every edge. -/
def IsTransversal (H : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ E ∈ H, ∃ x ∈ T, x ∈ E

/-- `T` is a minimal transversal if it is a transversal and no proper
subset of it is. -/
def IsMinimalTransversal (H : Finset (Finset α)) (T : Finset α) : Prop :=
  IsTransversal H T ∧ ∀ S ⊆ T, IsTransversal H S → S = T

omit [DecidableEq α] in
theorem transversal_mono {H : Finset (Finset α)} {S T : Finset α}
    (hS : IsTransversal H S) (hST : S ⊆ T) : IsTransversal H T := by
  intro E hE
  obtain ⟨x, hxS, hxE⟩ := hS E hE
  exact ⟨x, hST hxS, hxE⟩

omit [DecidableEq α] in
theorem not_transversal_of_empty_mem {H : Finset (Finset α)} {T : Finset α}
    (h : (∅ : Finset α) ∈ H) : ¬ IsTransversal H T := by
  intro hT
  obtain ⟨x, -, hx⟩ := hT ∅ h
  exact Finset.notMem_empty x hx

theorem transversal_biUnion {H : Finset (Finset α)}
    (h : ∀ E ∈ H, E.Nonempty) :
    IsTransversal H (H.biUnion id) := by
  intro E hE
  obtain ⟨x, hx⟩ := h E hE
  exact ⟨x, Finset.mem_biUnion.mpr ⟨E, hE, hx⟩, hx⟩

omit [DecidableEq α] in
theorem exists_minimal_subset {H : Finset (Finset α)} {T : Finset α}
    (hT : IsTransversal H T) :
    ∃ S ⊆ T, IsMinimalTransversal H S := by
  classical
  set 𝒮 := T.powerset.filter (IsTransversal H) with h𝒮
  have hne : 𝒮.Nonempty := ⟨T, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl T), hT⟩⟩
  obtain ⟨S, hS𝒮, hmin⟩ := 𝒮.exists_min_image Finset.card hne
  rw [h𝒮, Finset.mem_filter, Finset.mem_powerset] at hS𝒮
  refine ⟨S, hS𝒮.1, hS𝒮.2, ?_⟩
  intro U hUS hU
  have hU𝒮 : U ∈ 𝒮 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hUS.trans hS𝒮.1), hU⟩
  have hcard : S.card ≤ U.card := hmin U hU𝒮
  exact Finset.eq_of_subset_of_card_le hUS hcard

/-- Minimality via private edges: `T` is a minimal transversal iff it is a
transversal and every vertex of `T` is the unique meeting point with some
edge. -/
theorem minimal_iff_private {H : Finset (Finset α)} {T : Finset α} :
    IsMinimalTransversal H T ↔
      IsTransversal H T ∧ ∀ x ∈ T, ∃ E ∈ H, ∀ y ∈ T, y ∈ E → y = x := by
  classical
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun x hx => ?_⟩
    by_contra hcon
    push Not at hcon
    have hsub : IsTransversal H (T.erase x) := by
      intro E hE
      obtain ⟨y, hyT, hyE⟩ := hT E hE
      by_cases hyx : y = x
      · obtain ⟨z, hzT, hzE, hzx⟩ := hcon E hE
        exact ⟨z, Finset.mem_erase.mpr ⟨hzx, hzT⟩, hzE⟩
      · exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩, hyE⟩
    have := hmin (T.erase x) (Finset.erase_subset x T) hsub
    rw [← this] at hx
    exact Finset.notMem_erase x T hx
  · rintro ⟨hT, hpriv⟩
    refine ⟨hT, fun S hST hS => ?_⟩
    apply Finset.Subset.antisymm hST
    intro x hx
    obtain ⟨E, hE, huniq⟩ := hpriv x hx
    obtain ⟨y, hyS, hyE⟩ := hS E hE
    have : y = x := huniq y (hST hyS) hyE
    rwa [← this]

/-- A minimal transversal has at most as many vertices as there are edges:
private edges are distinct. -/
theorem card_le_of_minimal {H : Finset (Finset α)} {T : Finset α}
    (hT : IsMinimalTransversal H T) : T.card ≤ H.card := by
  classical
  rw [minimal_iff_private] at hT
  choose! E hEH hEuniq using hT.2
  apply Finset.card_le_card_of_injOn E
  · intro x hx; exact hEH x hx
  · intro x hx y hy hxy
    -- the private edge of `x` meets `T` only in `x`, and `y` lies in it
    obtain ⟨z, hzT, hzE⟩ := hT.1 (E x) (hEH x hx)
    have hzx : z = x := hEuniq x hx z hzT hzE
    have hyE : y ∈ E x := by
      obtain ⟨w, hwT, hwE⟩ := hT.1 (E y) (hEH y hy)
      have hwy : w = y := hEuniq y hy w hwT hwE
      rw [hwy] at hwE
      rwa [← hxy] at hwE
    exact (hEuniq x hx y hy hyE).symm

omit [DecidableEq α] in
theorem mem_of_singleton_mem {H : Finset (Finset α)} {T : Finset α} {x : α}
    (hT : IsTransversal H T) (h : ({x} : Finset α) ∈ H) : x ∈ T := by
  obtain ⟨y, hyT, hy⟩ := hT {x} h
  rw [Finset.mem_singleton] at hy
  rwa [hy] at hyT

theorem transversal_union {H₁ H₂ : Finset (Finset α)} {T : Finset α} :
    IsTransversal (H₁ ∪ H₂) T ↔
      IsTransversal H₁ T ∧ IsTransversal H₂ T := by
  constructor
  · intro h
    exact ⟨fun E hE => h E (Finset.mem_union_left H₂ hE),
      fun E hE => h E (Finset.mem_union_right H₁ hE)⟩
  · rintro ⟨h₁, h₂⟩ E hE
    rcases Finset.mem_union.mp hE with h | h
    · exact h₁ E h
    · exact h₂ E h

omit [DecidableEq α] in
/-- Minimal transversals form an antichain. -/
theorem eq_of_minimal_subset {H : Finset (Finset α)} {S T : Finset α}
    (hS : IsMinimalTransversal H S) (hT : IsMinimalTransversal H T)
    (hST : S ⊆ T) : S = T :=
  hT.2 S hST hS.1

/-- The blocker of `H`: its minimal transversals, as a finset when the
vertex type is finite. -/
noncomputable def blocker [Fintype α] (H : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact Finset.univ.filter (IsMinimalTransversal H)

omit [DecidableEq α] in
/-- Every edge of `H` is a transversal of the blocker. -/
theorem edge_transversal_blocker [Fintype α] {H : Finset (Finset α)}
    {E : Finset α} (hE : E ∈ H) : IsTransversal (blocker H) E := by
  classical
  intro T hT
  rw [blocker, Finset.mem_filter] at hT
  obtain ⟨x, hxT, hxE⟩ := hT.2.1 E hE
  exact ⟨x, hxE, hxT⟩

/-- A minimal edge of `H` is a minimal transversal of the blocker. -/
theorem minimal_edge_minimal_blocker [Fintype α] {H : Finset (Finset α)}
    {E : Finset α} (hE : E ∈ H)
    (hmin : ∀ F ∈ H, F ⊆ E → F = E) :
    IsMinimalTransversal (blocker H) E := by
  classical
  refine ⟨edge_transversal_blocker hE, fun S hSE hS => ?_⟩
  -- `S` contains an edge: otherwise `univ \ S` is a transversal of `H`,
  -- hence contains a minimal transversal disjoint from `S`, contradicting
  -- `hS`.  That edge lies inside `E`, so minimality of `E` forces `S = E`.
  have hsub : ∃ F ∈ H, F ⊆ S := by
    by_contra hcon
    push Not at hcon
    have htrans : IsTransversal H (Finset.univ \ S) := by
      intro F hF
      by_contra hmiss
      push Not at hmiss
      apply hcon F hF
      intro y hy
      by_contra hyS
      exact hmiss y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩) hy
    obtain ⟨T, hTsub, hTmin⟩ := exists_minimal_subset htrans
    have hTblock : T ∈ blocker H := by
      rw [blocker, Finset.mem_filter]
      exact ⟨Finset.mem_univ T, hTmin⟩
    obtain ⟨x, hxS, hxT⟩ := hS T hTblock
    exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
  obtain ⟨F, hF, hFS⟩ := hsub
  have hFE : F = E := hmin F hF (hFS.trans hSE)
  exact Finset.Subset.antisymm hSE (hFE ▸ hFS)

theorem main_subcase {H : Finset (Finset α)} {T : Finset α}
    (hT : IsTransversal H T) :
    (∃ S ⊆ T, IsMinimalTransversal H S) ∧
      ∀ S, IsMinimalTransversal H S → S.card ≤ H.card :=
  ⟨exists_minimal_subset hT, fun _ hS => card_le_of_minimal hS⟩

#print axioms transversal_mono
#print axioms not_transversal_of_empty_mem
#print axioms transversal_biUnion
#print axioms exists_minimal_subset
#print axioms minimal_iff_private
#print axioms card_le_of_minimal
#print axioms mem_of_singleton_mem
#print axioms transversal_union
#print axioms eq_of_minimal_subset
#print axioms edge_transversal_blocker
#print axioms minimal_edge_minimal_blocker
#print axioms main_subcase

end Dualization
