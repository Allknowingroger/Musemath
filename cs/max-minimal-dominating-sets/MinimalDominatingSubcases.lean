import Mathlib.Tactic

/-!
# max-minimal-dominating-sets — subcases (explicitly non-progress)

Stated problem: let `D(n)` be the largest number of minimal
dominating sets in a graph with `n` vertices.  Disjoint
octahedra (`K_{2,2,2}`) give `15^(n/6) ≈ 1.5704^n`
(Kratsch); the measure-and-conquer bound of Fomin,
Grandoni, Pyatkin and Stepanov gives `D(n) ≤ 1.7159^n`.
They conjecture that octahedra are extremal.  Improve the
upper bound, prove the conjecture, or find one graph `G`
with `D(G)^6 > 15^|V(G)|`.

This file uses its own explicit definitions below
(adjacency as a relation, domination and minimality for
finsets of vertices).  It is **not** claimed as a proof of
the posed target, and it does not improve either bound.

Genuine attempt: heuristic graph search (random graphs plus
edge-flip hill climbing, exact minimal-dominating-set
counts) over `n = 6..11` vertices found no graph beating
the octahedra ratio (best counts 15, 22, 36, 54, 90, 132;
the `n = 12` stage was killed incomplete as too slow).  The upper bound and the
conjecture resisted.

Proved subcases, explicitly non-progress (the known lower
bound construction, formalised):

* `minDom_oct_iff`: in the octahedron `K_{2,2,2}` (vertices
  `Fin 6`, adjacent iff they lie in different parts of the
  partition into three pairs), the minimal dominating sets
  are exactly the `2`-element subsets;
* `card_minDom_oct`: hence the octahedron has exactly
  `15 = C(6,2)` minimal dominating sets;
* `minDom_copies_iff`: a set in `k` disjoint copies is
  minimal dominating iff every fibre is;
* `card_minDom_copies`: hence `k` disjoint octahedra, on
  `6k` vertices, have exactly `15^k` minimal dominating
  sets — the Kratsch lower bound for `n` divisible by `6`.
-/

namespace MinimalDominatingSubcases

/-- `S` dominates for the adjacency relation `Adj` if every
vertex is in `S` or adjacent to a member of `S`. -/
def Dom {V : Type*} (Adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, u = v ∨ Adj u v

/-- `S` is minimal dominating if it dominates and removing
any member destroys domination. -/
def MinDom {V : Type*} [DecidableEq V] (Adj : V → V → Prop) (S : Finset V) : Prop :=
  Dom Adj S ∧ ∀ u ∈ S, ¬ Dom Adj (S.erase u)

instance {V : Type*} [Fintype V] [DecidableEq V] {Adj : V → V → Prop}
    [DecidableRel Adj] (S : Finset V) : Decidable (Dom Adj S) := by
  unfold Dom; infer_instance

instance {V : Type*} [Fintype V] [DecidableEq V] {Adj : V → V → Prop}
    [DecidableRel Adj] (S : Finset V) : Decidable (MinDom Adj S) := by
  unfold MinDom; infer_instance

theorem Dom.mono {V : Type*} {Adj : V → V → Prop} {S T : Finset V}
    (hST : S ⊆ T) (hS : Dom Adj S) : Dom Adj T := by
  intro v
  obtain ⟨u, hu, h⟩ := hS v
  exact ⟨u, hST hu, h⟩

/-- Adjacency in the octahedron `K_{2,2,2}`: vertices
`0..5` in parts `{0,1}`, `{2,3}`, `{4,5}`, adjacent iff in
different parts. -/
def OctAdj (a b : Fin 6) : Prop := a.val / 2 ≠ b.val / 2

instance : DecidableRel OctAdj := fun a b =>
  inferInstanceAs (Decidable (a.val / 2 ≠ b.val / 2))

theorem pair_dom {a b : Fin 6} (hab : a ≠ b) :
    Dom OctAdj {a, b} := by
  intro v
  fin_cases a <;> fin_cases b <;> fin_cases v <;>
    simp_all [OctAdj]

theorem singleton_not_dom (a : Fin 6) :
    ¬ Dom OctAdj {a} := by
  fin_cases a <;> decide

theorem minDom_oct_iff {S : Finset (Fin 6)} :
    MinDom OctAdj S ↔ S.card = 2 := by
  constructor
  · rintro ⟨hdom, hmin⟩
    rcases Nat.lt_trichotomy S.card 2 with h | h | h
    · interval_cases hc : S.card
      · rw [Finset.card_eq_zero] at hc
        subst hc
        obtain ⟨u, hu, -⟩ := hdom 0
        simp at hu
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
        exact absurd hdom (singleton_not_dom a)
    · exact h
    · obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      have hcard : 2 ≤ (S.erase u).card := by
        rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.one_lt_card (s := S.erase u)).mp (by omega)
      have hpair : Dom OctAdj ({x, y} : Finset (Fin 6)) :=
        pair_dom hxy
      have hsub : ({x, y} : Finset (Fin 6)) ⊆ S.erase u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact absurd (hpair.mono hsub) (hmin u hu)
  · intro hcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    refine ⟨pair_dom hab, ?_⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have h1 : ({u, b} : Finset (Fin 6)).erase u = {b} := by
        rw [Finset.erase_insert (by simp [hab])]
      rw [h1]; exact singleton_not_dom b
    · have h2 : ({a, u} : Finset (Fin 6)).erase u = {a} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hzb, rfl | rfl⟩
          · rfl
          · exact absurd rfl hzb
        · rintro rfl
          exact ⟨hab, Or.inl rfl⟩
      rw [h2]; exact singleton_not_dom a

theorem card_minDom_oct :
    Fintype.card {S : Finset (Fin 6) // MinDom OctAdj S} = 15 := by
  have e : {S : Finset (Fin 6) // MinDom OctAdj S} ≃
      {S : Finset (Fin 6) // S.card = 2} :=
    Equiv.subtypeEquivRight fun _ => minDom_oct_iff
  rw [Fintype.card_congr e, Fintype.card_finset_len]
  decide

/-- Adjacency in `k` disjoint copies of the octahedron. -/
def CopiesAdj (k : ℕ) (x y : Fin k × Fin 6) : Prop :=
  x.1 = y.1 ∧ OctAdj x.2 y.2

instance (k : ℕ) : DecidableRel (CopiesAdj k) := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ OctAdj x.2 y.2))

/-- The fibre of `S` over copy `i`. -/
def fiber {k : ℕ} (S : Finset (Fin k × Fin 6)) (i : Fin k) :
    Finset (Fin 6) :=
  Finset.univ.filter fun v => (i, v) ∈ S

theorem mem_fiber {k : ℕ} {S : Finset (Fin k × Fin 6)}
    {i : Fin k} {v : Fin 6} :
    v ∈ fiber S i ↔ (i, v) ∈ S := by
  simp [fiber]

theorem fiber_erase {k : ℕ} {S : Finset (Fin k × Fin 6)}
    {i : Fin k} {a : Fin 6} :
    fiber (S.erase (i, a)) i = (fiber S i).erase a := by
  ext v
  simp [fiber, Prod.ext_iff]

theorem dom_fiber_of_dom {k : ℕ} {S : Finset (Fin k × Fin 6)}
    (hS : Dom (CopiesAdj k) S) (i : Fin k) :
    Dom OctAdj (fiber S i) := by
  intro v
  obtain ⟨u, hu, h⟩ := hS (i, v)
  refine ⟨u.2, mem_fiber.mpr ?_, ?_⟩
  · have : u = (i, u.2) := by
      rcases h with h | ⟨h1, -⟩
      · rw [h]
      · exact Prod.ext h1 rfl
    rwa [this] at hu
  · rcases h with h | ⟨-, h2⟩
    · left
      have := congrArg Prod.snd h
      simpa using this
    · right; exact h2

theorem minDom_copies_iff {k : ℕ} {S : Finset (Fin k × Fin 6)} :
    MinDom (CopiesAdj k) S ↔
      ∀ i, MinDom OctAdj (fiber S i) := by
  constructor
  · rintro ⟨hdom, hmin⟩ i
    refine ⟨dom_fiber_of_dom hdom i, ?_⟩
    intro a ha
    rw [mem_fiber] at ha
    intro hfib
    apply hmin (i, a) ha
    rintro ⟨j, w⟩
    by_cases hji : j = i
    · subst hji
      obtain ⟨b, hb, h⟩ := hfib w
      rw [Finset.mem_erase] at hb
      rw [mem_fiber] at hb
      refine ⟨(j, b), Finset.mem_erase.mpr ⟨?_, hb.2⟩, ?_⟩
      · simp [hb.1]
      · rcases h with h | h
        · left; rw [h]
        · right; exact ⟨rfl, h⟩
    · obtain ⟨u, hu, h⟩ := hdom (j, w)
      refine ⟨u, Finset.mem_erase.mpr ⟨?_, hu⟩, h⟩
      intro huu
      rcases h with h | ⟨h1, -⟩
      · apply hji
        have : (j, w) = (i, a) := by rw [← h, huu]
        exact congrArg Prod.fst this
      · apply hji
        simp only [huu] at h1
        exact h1.symm
  · intro hfiber
    constructor
    · rintro ⟨i, v⟩
      obtain ⟨b, hb, h⟩ := (hfiber i).1 v
      rw [mem_fiber] at hb
      refine ⟨(i, b), hb, ?_⟩
      rcases h with h | h
      · left; rw [h]
      · right; exact ⟨rfl, h⟩
    · rintro ⟨i, a⟩ hu hdom
      have hu : a ∈ fiber S i := mem_fiber.mpr hu
      have := dom_fiber_of_dom hdom i
      rw [fiber_erase] at this
      exact (hfiber i).2 a hu this

/-- The union of a family of fibres, one per copy. -/
def unionFibers {k : ℕ} (f : Fin k → Finset (Fin 6)) :
    Finset (Fin k × Fin 6) :=
  Finset.univ.biUnion fun i => (f i).image fun v => (i, v)

theorem fiber_unionFibers {k : ℕ} (f : Fin k → Finset (Fin 6))
    (i : Fin k) : fiber (unionFibers f) i = f i := by
  ext v
  simp [fiber, unionFibers, Prod.ext_iff]

theorem unionFibers_fiber {k : ℕ} (S : Finset (Fin k × Fin 6)) :
    unionFibers (fiber S) = S := by
  ext ⟨i, v⟩
  simp [unionFibers, fiber, Prod.ext_iff]

theorem card_minDom_copies (k : ℕ) :
    Fintype.card {S : Finset (Fin k × Fin 6) //
      MinDom (CopiesAdj k) S} = 15 ^ k := by
  have e : {S : Finset (Fin k × Fin 6) // MinDom (CopiesAdj k) S} ≃
      ∀ i : Fin k, {T : Finset (Fin 6) // MinDom OctAdj T} := by
    refine ⟨fun S i => ⟨fiber S.1 i, minDom_copies_iff.mp S.2 i⟩,
      fun f => ⟨unionFibers fun i => (f i).1, by
        rw [minDom_copies_iff]
        intro i
        rw [fiber_unionFibers]
        exact (f i).2⟩, ?_, ?_⟩
    · intro S
      apply Subtype.ext
      show unionFibers (fiber S.1) = S.1
      exact unionFibers_fiber S.1
    · intro f
      funext i
      apply Subtype.ext
      show fiber (unionFibers fun i => (f i).1) i = (f i).1
      exact fiber_unionFibers _ i
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [card_minDom_oct]

theorem main_subcase (k : ℕ) :
    Fintype.card (Fin k × Fin 6) = 6 * k ∧
    Fintype.card {S : Finset (Fin k × Fin 6) //
      MinDom (CopiesAdj k) S} = 15 ^ k := by
  refine ⟨?_, card_minDom_copies k⟩
  simp [Fintype.card_prod, mul_comm]

#print axioms minDom_oct_iff
#print axioms card_minDom_oct
#print axioms minDom_copies_iff
#print axioms card_minDom_copies
#print axioms main_subcase

end MinimalDominatingSubcases
