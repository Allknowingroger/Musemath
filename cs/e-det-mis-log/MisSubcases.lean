import Mathlib.Tactic

/-!
# Deterministic MIS in O(log n) LOCAL rounds — subcases (non-progress)

Stated problem: deterministic maximal independent set in `O(log n)`
LOCAL rounds (known: `Õ(log^(5/3) n)` rounds).  This file uses its
own explicit definitions and is **not** claimed as a proof of the
posed target: no distributed algorithm, round bound, or lower bound
is given.

What is proved is the elementary landscape.  An independent set has
no edge inside it; a maximal one dominates every vertex.  Every
independent set extends to a maximal one (maximum-cardinality
extension in a finite graph).  The vertices that are strict local
minima of an identifier labelling — what joins in one round of
parallel ID-order greedy — form an independent set, and a global
minimum identifier always joins, so one round always makes progress
on a nonempty graph.  In a clique an independent set has at most one
vertex, and in an edgeless graph the only maximal independent set is
everything.

Genuine attempt (side probes, not formalised, mis101_search.py):
parallel ID-order greedy (local minima join, neighbours removed)
took `n/2` rounds on paths/cycles with monotone identifiers
(512 rounds at `n = 1024`), but only mean about `3.1` rounds with
random identifiers there, mean `4.12` on a `64 × 64` grid, and mean
`5.10` (max 6) on matching-union graphs with `n = 5000`, degree
about 10.  So that deterministic rule is worst-case linear, and no
`O(log n)` deterministic algorithm or lower bound was found.
-/

namespace MisSubcases

variable {V : Type*}
variable {adj : V → V → Prop}

/-- An independent set: no edge with both ends inside. -/
def Independent (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v

/-- A maximal independent set: independent, and every outside vertex
has a neighbour inside. -/
def Maximal (adj : V → V → Prop) (S : Finset V) : Prop :=
  Independent adj S ∧ ∀ v, v ∉ S → ∃ u ∈ S, adj v u

theorem independent_empty : Independent adj ∅ := by
  intro u hu
  simp at hu

theorem independent_singleton {v : V} (h : ¬ adj v v) :
    Independent adj {v} := by
  intro u hu w hw
  simp only [Finset.mem_singleton] at hu hw
  subst hu; subst hw; exact h

theorem independent_subset {S T : Finset V} (hT : Independent adj T)
    (h : S ⊆ T) : Independent adj S :=
  fun u hu v hv => hT u (h hu) v (h hv)

theorem independent_insert [DecidableEq V] {v : V} {S : Finset V} :
    Independent adj (insert v S) ↔
      Independent adj S ∧ ¬ adj v v ∧
        (∀ u ∈ S, ¬ adj v u) ∧ (∀ u ∈ S, ¬ adj u v) := by
  constructor
  · intro h
    refine ⟨independent_subset h (Finset.subset_insert v S),
      h v (Finset.mem_insert_self v S) v (Finset.mem_insert_self v S),
      fun u hu => h v (Finset.mem_insert_self v S) u
        (Finset.mem_insert_of_mem hu),
      fun u hu => h u (Finset.mem_insert_of_mem hu) v
        (Finset.mem_insert_self v S)⟩
  · rintro ⟨hS, hvv, hv, h'v⟩ u hu w hw
    simp only [Finset.mem_insert] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact hvv
    · exact hv w hw
    · exact h'v u hu
    · exact hS u hu w hw

theorem independent_union [DecidableEq V] {S T : Finset V}
    (hS : Independent adj S) (hT : Independent adj T)
    (hcross : ∀ u ∈ S, ∀ v ∈ T, ¬ adj u v)
    (hcross' : ∀ u ∈ T, ∀ v ∈ S, ¬ adj u v) :
    Independent adj (S ∪ T) := by
  intro u hu v hv
  simp only [Finset.mem_union] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hS u hu v hv
  · exact hcross u hu v hv
  · exact hcross' u hu v hv
  · exact hT u hu v hv

/-- A maximal independent set dominates: every vertex is in it or
adjacent to a member. -/
theorem maximal_dominating {S : Finset V} (h : Maximal adj S) :
    ∀ v, v ∈ S ∨ ∃ u ∈ S, adj v u := by
  intro v
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · exact Or.inr (h.2 v hv)

theorem maximal_iff {S : Finset V} :
    Maximal adj S ↔ Independent adj S ∧
      ∀ v, v ∈ S ∨ ∃ u ∈ S, adj v u := by
  constructor
  · intro h; exact ⟨h.1, maximal_dominating h⟩
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun v hv => ?_⟩
    rcases hdom v with h | h
    · exact absurd h hv
    · exact h

/-- Every independent set in a finite loopless symmetric graph
extends to a maximal independent set. -/
theorem exists_maximal_superset [DecidableEq V] [Fintype V] (hsymm : ∀ u v, adj u v → adj v u)
    (hloop : ∀ v, ¬ adj v v) {S : Finset V}
    (hS : Independent adj S) :
    ∃ T, S ⊆ T ∧ Maximal adj T := by
  classical
  set family : Finset (Finset V) :=
    Finset.univ.filter (fun T => S ⊆ T ∧ Independent adj T) with hfam
  have hne : family.Nonempty := by
    refine ⟨S, ?_⟩
    simp [hfam, hS]
  obtain ⟨T, hTmem, hTmax⟩ :=
    Finset.exists_max_image family Finset.card hne
  simp only [hfam, Finset.mem_filter, Finset.mem_univ, true_and] at hTmem
  obtain ⟨hST, hTind⟩ := hTmem
  refine ⟨T, hST, hTind, ?_⟩
  intro v hv
  by_contra hcon
  push Not at hcon
  -- inserting `v` keeps independence, contradicting maximality of card
  have hinsert : Independent adj (insert v T) := by
    rw [independent_insert]
    refine ⟨hTind, hloop v, fun u hu => hcon u hu,
      fun u hu hadj => hcon u hu (hsymm u v hadj)⟩
  have hmem : insert v T ∈ family := by
    simp only [hfam, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun x hx => Finset.mem_insert_of_mem (hST hx), hinsert⟩
  have hle := hTmax (insert v T) hmem
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

theorem exists_maximal [DecidableEq V] [Fintype V] (hsymm : ∀ u v, adj u v → adj v u)
    (hloop : ∀ v, ¬ adj v v) :
    ∃ T : Finset V, Maximal adj T := by
  obtain ⟨T, -, hT⟩ := exists_maximal_superset hsymm hloop independent_empty
  exact ⟨T, hT⟩

/-- Strict local minima of an identifier labelling. -/
def LocalMin (adj : V → V → Prop) (id : V → ℕ) (v : V) : Prop :=
  ∀ u, adj v u → id v < id u

/-- The set of strict local minima. -/
noncomputable def localMinSet [Fintype V] (adj : V → V → Prop)
    (id : V → ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (LocalMin adj id)

theorem mem_localMinSet [Fintype V] {id : V → ℕ} {v : V} :
    v ∈ localMinSet adj id ↔ LocalMin adj id v := by
  classical
  simp [localMinSet]

/-- One round of parallel ID-order greedy joins an independent set:
two adjacent local minima would each need the smaller identifier. -/
theorem localMin_independent [Fintype V]
    (hsymm : ∀ u v, adj u v → adj v u) (id : V → ℕ) :
    Independent adj (localMinSet adj id) := by
  intro u hu v hv hadj
  rw [mem_localMinSet] at hu hv
  have h1 := hu v hadj
  have h2 := hv u (hsymm u v hadj)
  omega

/-- A vertex with globally minimum identifier (unique identifiers)
is a local minimum, so one greedy round joins somebody. -/
theorem exists_localMin [Fintype V] [Nonempty V] (hloop : ∀ v, ¬ adj v v)
    {id : V → ℕ} (hid : Function.Injective id) :
    ∃ v, LocalMin adj id v := by
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_min_image Finset.univ id Finset.univ_nonempty
  refine ⟨v, fun u hadj => ?_⟩
  have hle := hv u (Finset.mem_univ u)
  have hne : v ≠ u := by
    intro h; subst h; exact hloop v hadj
  have hne' : id v ≠ id u := fun h => hne (hid h)
  omega

/-- In a clique, an independent set has at most one vertex. -/
theorem card_le_one_of_clique
    (hclique : ∀ u v : V, u ≠ v → adj u v)
    {S : Finset V} (hS : Independent adj S) : S.card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  exact hS a ha b hb (hclique a b hab)

/-- In an edgeless graph, the only maximal independent set is
everything. -/
theorem maximal_eq_univ_of_edgeless [DecidableEq V] [Fintype V]
    (hedge : ∀ u v : V, ¬ adj u v)
    {S : Finset V} (h : Maximal adj S) : S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  by_contra hv
  obtain ⟨u, -, hadj⟩ := h.2 v hv
  exact hedge v u hadj

theorem main_subcase [DecidableEq V] [Fintype V] (hsymm : ∀ u v, adj u v → adj v u)
    (hloop : ∀ v, ¬ adj v v) (id : V → ℕ) :
    (∃ T : Finset V, Maximal adj T) ∧
      Independent adj (localMinSet adj id) ∧
      ∀ {S : Finset V}, Maximal adj S →
        ∀ v, v ∈ S ∨ ∃ u ∈ S, adj v u :=
  ⟨exists_maximal hsymm hloop, localMin_independent hsymm id,
    fun h => maximal_dominating h⟩

#print axioms independent_insert
#print axioms independent_union
#print axioms maximal_iff
#print axioms exists_maximal_superset
#print axioms localMin_independent
#print axioms exists_localMin
#print axioms card_le_one_of_clique
#print axioms maximal_eq_univ_of_edgeless
#print axioms main_subcase

end MisSubcases
