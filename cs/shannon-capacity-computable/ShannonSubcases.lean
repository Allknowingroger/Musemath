import Mathlib.Tactic

/-!
# shannon-capacity-computable — subcases (explicitly non-progress)

For a finite graph `G`, `Θ(G) = sup_k α(G^⊠k)^(1/k)` where
`α` is the independence number of the strong power.  Whether
`Θ(G)` can be approximated from above by an algorithm (hence
computed to arbitrary precision) is the posed target; it is
open, and nothing here touches it.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.

Genuine attempt (side probe, not formalised; see the evidence
README): exact branch-and-bound independence numbers
`α(C₅)=2`, `α(C₅^⊠2)=5`, `α(C₇)=3`, `α(C₇^⊠2)=10`,
`α(Petersen)=4`; the Petersen square computation timed out
incomplete and was not used.  No upper-approximation method
was found.

Proved here, explicitly non-progress:
* the product of two independent sets is independent in the
  strong product (`indep_prod`), so independence numbers are
  supermultiplicative along squares in the existential sense
  (`exists_indep_sq_card`);
* in a complete graph every independent set has at most one
  vertex (`card_le_one_of_complete`);
* in an edgeless graph the whole vertex set is independent
  (`indep_univ_of_edgeless`);
* the 5-cycle has an explicit independent set of size 2 and
  its strong square an explicit independent set of size 5
  (`c5_indep`, `c5_sq_indep`), the classical `Θ(C₅) ≥ √5`
  lower-bound witness.
-/

namespace ShannonCS

/-- A graph on `V`: a symmetric irreflexive adjacency relation. -/
structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- An independent set: distinct members are non-adjacent. -/
def Indep {V : Type*} (G : Graph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.adj x y

/-- The strong product: distinct pairs are adjacent when every
coordinate is equal or adjacent. -/
def strong {V W : Type*} (G : Graph V) (H : Graph W) :
    Graph (V × W) where
  adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.adj p.1 q.1) ∧
    (p.2 = q.2 ∨ H.adj p.2 q.2)
  symm := by
    rintro p q ⟨hne, h1, h2⟩
    refine ⟨fun h => hne h.symm, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (G.symm h)
    · rcases h2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (H.symm h)
  irrefl := fun p h => h.1 rfl

/-- The product of two independent sets is independent in the
strong product. -/
theorem indep_prod {V W : Type*} {G : Graph V} {H : Graph W}
    {s : Finset V} {t : Finset W} (hs : Indep G s)
    (ht : Indep H t) : Indep (strong G H) (s ×ˢ t) := by
  intro p hp q hq hpq hadj
  rw [Finset.mem_product] at hp hq
  obtain ⟨-, h1, h2⟩ := hadj
  rcases h1 with h1 | h1
  · -- first coordinates equal, so second differ and are adjacent
    have hne : p.2 ≠ q.2 := fun h =>
      hpq (Prod.ext h1 h)
    rcases h2 with h2 | h2
    · exact hne h2
    · exact ht p.2 hp.2 q.2 hq.2 hne h2
  · have hne : p.1 ≠ q.1 := fun h => G.irrefl p.1 (h ▸ h1)
    exact hs p.1 hp.1 q.1 hq.1 hne h1

/-- Supermultiplicativity along squares, existential form: an
independent set of size `a` yields one of size `a ^ 2` in the
strong square. -/
theorem exists_indep_sq_card {V : Type*} {G : Graph V}
    {s : Finset V} (hs : Indep G s) :
    ∃ t : Finset (V × V), Indep (strong G G) t ∧
      t.card = s.card ^ 2 := by
  refine ⟨s ×ˢ s, indep_prod hs hs, ?_⟩
  rw [Finset.card_product, sq]

/-- In a complete graph, every independent set has at most
one vertex. -/
theorem card_le_one_of_complete {V : Type*} {G : Graph V}
    (hG : ∀ x y : V, x ≠ y → G.adj x y) {s : Finset V}
    (hs : Indep G s) : s.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  exact hs x hx y hy hne (hG x y hne)

/-- In an edgeless graph, the whole vertex set is
independent. -/
theorem indep_univ_of_edgeless {V : Type*} [Fintype V]
    {G : Graph V} (hG : ∀ x y : V, ¬ G.adj x y) :
    Indep G Finset.univ :=
  fun x _ y _ _ => hG x y

/-- The 5-cycle on `Fin 5`: adjacent when they differ by
`±1` modulo 5, expressed with natural-number residues. -/
def c5 : Graph (Fin 5) where
  adj x y := (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val
  symm := by
    intro x y h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  irrefl := by
    intro x h
    have hx : x.val < 5 := x.isLt
    rcases h with h | h <;> omega

/-- `{0, 2}` is independent in the 5-cycle. -/
theorem c5_indep : Indep c5 {0, 2} := by
  intro x hx y hy hne hadj
  fin_cases hx <;> fin_cases hy <;> simp_all [c5]

/-- The classical 5-set in the strong square of the 5-cycle:
`(0,0), (1,2), (2,4), (3,1), (4,3)`. -/
theorem c5_sq_indep :
    Indep (strong c5 c5)
      {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)} := by
  intro p hp q hq hpq hadj
  fin_cases hp <;> fin_cases hq <;>
    simp_all [strong, c5]

/-- The square witness has cardinality 5, against
`α(C₅) = 2`: the `Θ(C₅) ≥ √5` lower-bound data. -/
theorem c5_sq_card :
    ({(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)} :
      Finset (Fin 5 × Fin 5)).card = 5 := by
  decide

end ShannonCS

#print axioms ShannonCS.indep_prod
#print axioms ShannonCS.exists_indep_sq_card
#print axioms ShannonCS.card_le_one_of_complete
#print axioms ShannonCS.indep_univ_of_edgeless
#print axioms ShannonCS.c5_indep
#print axioms ShannonCS.c5_sq_indep
#print axioms ShannonCS.c5_sq_card
