import Mathlib.Tactic

/-!
# Chromatic number in 2^n time and polynomial space — subcases

Stated problem (b2-tcs-6728): compute the chromatic number of an
n-vertex graph in `2^n` time and polynomial space.  This file uses
its own explicit definitions and is **not** claimed as a proof of
the posed target: no algorithm, running-time bound or space bound
is given.

What is proved is the elementary landscape a subset-based
algorithm manipulates: colour classes of a proper colouring are
independent sets; a clique forces that many colours; if every
independent set has at most `a` vertices then a proper
`k`-colouring forces `n ≤ k * a`; there are exactly `2^n` vertex
subsets (the subset-DP state count) and at most `k^n` colourings;
the edgeless graph admits every colouring and the complete graph
admits exactly the injective ones.

Genuine attempt (side probes, not formalised,
chromatic111_search.py): exact chromatic numbers by subset DP over
independent sets on random graphs, and inclusion–exclusion
colouring counts `P_G(k) = ∑_{A ⊆ E} (-1)^|A| k^{components(A)}`
checked against brute force.  No `2^n`-time polynomial-space
algorithm and no lower bound was found.
-/

namespace Chromatic

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Adj : V → V → Prop}

/-- A proper colouring with colours in `Fin k`. -/
def Proper (Adj : V → V → Prop) {C : Type*} (f : V → C) : Prop :=
  ∀ u v, Adj u v → f u ≠ f v

/-- An independent set: no edge inside. -/
def Independent (Adj : V → V → Prop) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ Adj u v

omit [Fintype V] [DecidableEq V] in
theorem proper_comp_injective {C D : Type*} {f : V → C} {g : C → D}
    (hf : Proper Adj f) (hg : Function.Injective g) : Proper Adj (g ∘ f) := by
  intro u v huv h
  exact hf u v huv (hg h)

omit [DecidableEq V] in
/-- Colour classes of a proper colouring are independent. -/
theorem independent_fibre {C : Type*} [DecidableEq C] {f : V → C} (hf : Proper Adj f) (i : C) :
    Independent Adj (Finset.univ.filter (fun v => f v = i)) := by
  intro u hu v hv huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hf u v huv (hu.trans hv.symm)

omit [DecidableEq V] in
/-- A proper colouring is the same as a partition into independent
colour classes (one direction; the classes are the fibres). -/
theorem exists_independent_fibres {C : Type*} [DecidableEq C] {f : V → C} (hf : Proper Adj f) :
    ∀ i : C, Independent Adj (Finset.univ.filter (fun v => f v = i)) :=
  fun i => independent_fibre hf i

omit [Fintype V] [DecidableEq V] in
/-- Subsets of independent sets are independent. -/
theorem independent_subset {s t : Finset V} (hs : Independent Adj s)
    (h : t ⊆ s) : Independent Adj t :=
  fun u hu v hv => hs u (h hu) v (h hv)

omit [Fintype V] in
/-- A clique (pairwise adjacent set) forces that many colours. -/
theorem card_clique_le {C : Type*} [Fintype C] {f : V → C} (hf : Proper Adj f)
    {s : Finset V} (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Adj u v) :
    s.card ≤ Fintype.card C := by
  have hinj : Set.InjOn f s := by
    intro u hu v hv huv
    by_contra hne
    exact hf u v (hs u hu v hv hne) huv
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn f (fun x _ => Finset.mem_univ (f x)) hinj

omit [DecidableEq V] in
/-- If every independent set has at most `a` vertices, a proper
`k`-colouring forces `n ≤ k * a`: the colour classes partition
the vertex set. -/
theorem card_le_mul_of_proper {C : Type*} [Fintype C] [DecidableEq C]
    {a : ℕ} {f : V → C} (hf : Proper Adj f)
    (ha : ∀ s : Finset V, Independent Adj s → s.card ≤ a) :
    Fintype.card V ≤ Fintype.card C * a := by
  have hsum : Fintype.card V
      = ∑ i : C, (Finset.univ.filter (fun v => f v = i)).card := by
    rw [Fintype.card, Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ) (t := Finset.univ) (f := f)
      (fun v _ => Finset.mem_univ (f v))]
  rw [hsum]
  calc ∑ i : C, (Finset.univ.filter (fun v => f v = i)).card
      ≤ ∑ _i : C, a :=
        Finset.sum_le_sum fun i _ => ha _ (independent_fibre hf i)
    _ = Fintype.card C * a := by simp

omit [Fintype V] [DecidableEq V] in
/-- The identity colouring is proper when adjacency is irreflexive:
`n` colours always suffice. -/
theorem proper_id (hirr : ∀ v, ¬ Adj v v) : Proper Adj (fun v : V => v) := by
  intro u v huv h
  subst h
  exact hirr u huv

omit [DecidableEq V] in
/-- There are exactly `2^n` vertex subsets: the state count of a
subset DP over the vertex set. -/
theorem card_finset_eq : Fintype.card (Finset V) = 2 ^ Fintype.card V := by
  simp

/-- At most `k^n` colourings with `k` colours (proper or not). -/
theorem card_colourings_le (k : ℕ) :
    Fintype.card {f : V → Fin k // Proper Adj f} ≤ k ^ Fintype.card V := by
  calc Fintype.card {f : V → Fin k // Proper Adj f}
      ≤ Fintype.card (V → Fin k) :=
        Fintype.card_subtype_le _
    _ = k ^ Fintype.card V := by simp

omit [DecidableEq V] in
/-- Independent sets number at most `2^n`. -/
theorem card_independent_le :
    Fintype.card {s : Finset V // Independent Adj s} ≤ 2 ^ Fintype.card V := by
  calc Fintype.card {s : Finset V // Independent Adj s}
      ≤ Fintype.card (Finset V) := Fintype.card_subtype_le _
    _ = 2 ^ Fintype.card V := card_finset_eq

omit [Fintype V] [DecidableEq V] in
/-- On the edgeless graph every colouring is proper. -/
theorem proper_of_no_edges (h : ∀ u v, ¬ Adj u v) {C : Type*} (f : V → C) :
    Proper Adj f :=
  fun u v huv => absurd huv (h u v)

omit [Fintype V] [DecidableEq V] in
/-- On the complete graph (every distinct pair adjacent), proper
colourings are exactly the injective ones. -/
theorem proper_complete_iff {k : ℕ} {f : V → Fin k}
    (h : ∀ u v, u ≠ v → Adj u v) (hirr : ∀ v, ¬ Adj v v) :
    Proper Adj f ↔ Function.Injective f := by
  constructor
  · intro hf u v huv
    by_contra hne
    exact hf u v (h u v hne) huv
  · intro hf u v huv hEq
    have huv' : u = v := hf hEq
    exact hirr u (huv' ▸ huv)

/-- A `b`-bit summary distinguishes at most `2^b` values: the
polynomial-space shadow (a poly-space state has polynomially many
bits, hence only `2^{poly n}` states). -/
theorem card_le_pow_of_injective_encode {α : Type*} [Fintype α] {b : ℕ}
    {e : α → Fin (2 ^ b)} (he : Function.Injective e) :
    Fintype.card α ≤ 2 ^ b := by
  calc Fintype.card α ≤ Fintype.card (Fin (2 ^ b)) :=
        Fintype.card_le_of_injective e he
    _ = 2 ^ b := Fintype.card_fin _

/-- Explicit small case: the triangle needs 3 colours, and
2 colours do not suffice. -/
theorem triangle_not_two_colourable :
    ¬ ∃ f : Fin 3 → Fin 2, Proper (fun u v : Fin 3 => u ≠ v) f := by
  rintro ⟨f, hf⟩
  have h := card_clique_le (Adj := fun u v : Fin 3 => u ≠ v) hf
    (s := Finset.univ) (fun u _ v _ hne => hne)
  simp at h

theorem main_subcase {C : Type*} [Fintype C] [DecidableEq C]
    {a : ℕ} {f : V → C} (hf : Proper Adj f)
    (ha : ∀ s : Finset V, Independent Adj s → s.card ≤ a)
    {s : Finset V} (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Adj u v) :
    s.card ≤ Fintype.card C ∧ Fintype.card V ≤ Fintype.card C * a ∧
      Fintype.card (Finset V) = 2 ^ Fintype.card V :=
  ⟨card_clique_le hf hs, card_le_mul_of_proper hf ha, card_finset_eq⟩

end Chromatic

#print axioms Chromatic.proper_comp_injective
#print axioms Chromatic.independent_fibre
#print axioms Chromatic.exists_independent_fibres
#print axioms Chromatic.independent_subset
#print axioms Chromatic.card_clique_le
#print axioms Chromatic.card_le_mul_of_proper
#print axioms Chromatic.proper_id
#print axioms Chromatic.card_finset_eq
#print axioms Chromatic.card_colourings_le
#print axioms Chromatic.card_independent_le
#print axioms Chromatic.proper_of_no_edges
#print axioms Chromatic.proper_complete_iff
#print axioms Chromatic.card_le_pow_of_injective_encode
#print axioms Chromatic.triangle_not_two_colourable
#print axioms Chromatic.main_subcase
