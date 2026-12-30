import Mathlib.Tactic

/-!
# k6-minor-free-hom-distinguishing-closed — subcases (explicitly non-progress)

Stated problem (title): is the class of K6-minor-free graphs
homomorphism-distinguishing closed?  Catalogue known: closed for
K_t-minor-free classes with t ≤ 5.  Own explicit definitions
below; not claimed as a proof of the posed target.  No
homomorphism-distinguishing closure theorem, minor-structure
argument, or counterexample is formalised; only elementary
shadows: homomorphisms compose and include identities,
homomorphism counts are bounded by all maps, a clique domain
forces injectivity (so a 6-clique cannot map into a graph with
no 6-clique, and colourings are homomorphisms into a complete
graph), branch-set (minor) shadows, and profile-equality basics.

Genuine attempt (side probe, k6hom168_search.py, not formalised):
homomorphism profiles from K1,K2,K3,K4,P3,P4,C4,C5,S5 over all
1024 graphs on 5 vertices gave 34 distinct profiles, and sampled
colliding pairs were always isomorphic (0/192 non-isomorphic);
400 random graphs on 6 vertices gave 122 profiles with 0/262
sampled non-isomorphic collisions.  Small profiles already
separate these graphs, but nothing here touches closure of the
K6-minor-free class.  No closure proof and no counterexample
was found.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only, returned no exact-ID or exact-title issue (one
non-matching tokenised upstream result counted only), no
repository, and code hits only at dossier/data/atlas mirror
paths, no `proofs/` path.  No bodies read, nothing used or
copied.  Musemath-only regardless.
-/

namespace K6Hom

attribute [local instance] Classical.propDecidable

variable {V W X : Type*}

/-- Own graph notion: a symmetric irreflexive adjacency relation. -/
structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  irrefl : ∀ v, ¬ adj v v

/-- A graph homomorphism preserves adjacency. -/
def IsHom (G : Graph V) (H : Graph W) (f : V → W) : Prop :=
  ∀ u v, G.adj u v → H.adj (f u) (f v)

theorem isHom_id (G : Graph V) : IsHom G G id := fun _ _ h => h

theorem isHom_comp {G : Graph V} {H : Graph W} {K : Graph X}
    {f : V → W} {g : W → X} (hf : IsHom G H f) (hg : IsHom H K g) :
    IsHom G K (g ∘ f) := fun u v h => hg _ _ (hf u v h)

/-- Complete graph on a type: adjacency is inequality. -/
def complete (V : Type*) : Graph V where
  adj u v := u ≠ v
  symm h := Ne.symm h
  irrefl _ h := h rfl

/-- Edgeless graph. -/
def edgeless (V : Type*) : Graph V where
  adj _ _ := False
  symm h := h.elim
  irrefl _ h := h

theorem isHom_edgeless (H : Graph W) (f : V → W) :
    IsHom (edgeless V) H f := fun _ _ h => h.elim

/-- Homomorphisms into a complete graph are exactly proper colourings. -/
theorem isHom_complete_iff (G : Graph V) (f : V → W) :
    IsHom G (complete W) f ↔ ∀ u v, G.adj u v → f u ≠ f v :=
  Iff.rfl

/-- A clique: pairwise adjacent distinct vertices. -/
def IsClique (G : Graph V) (s : Finset V) : Prop :=
  ∀ u v, u ∈ s → v ∈ s → u ≠ v → G.adj u v

/-- A homomorphism is injective on a clique. -/
theorem injOn_of_clique {G : Graph V} {H : Graph W} {f : V → W}
    (hf : IsHom G H f) {s : Finset V} (hs : IsClique G s) :
    Set.InjOn f s := by
  intro u hu v hv hEq
  by_contra hne
  exact H.irrefl (f u) (hEq ▸ hf u v (hs u v (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hne))

/-- Hence a clique has at most as many vertices as the codomain. -/
theorem card_clique_le [Fintype W] [DecidableEq V] {G : Graph V} {H : Graph W} {f : V → W}
    (hf : IsHom G H f) {s : Finset V} (hs : IsClique G s) :
    s.card ≤ Fintype.card W := by
  have h := Finset.card_le_card_of_injOn f
    (fun u _ => Finset.mem_univ (f u)) (injOn_of_clique hf hs)
  simpa using h

/-- In particular a 6-clique in the domain forces at least six
vertices in any homomorphic image graph. -/
theorem six_le_card_of_clique [Fintype W] [DecidableEq V] {G : Graph V} {H : Graph W} {f : V → W}
    (hf : IsHom G H f) {s : Finset V} (hs : IsClique G s)
    (hcard : s.card = 6) : 6 ≤ Fintype.card W := by
  rw [← hcard]; exact card_clique_le hf hs

/-- If the codomain has no 6-clique, no 6-clique maps into it
injectively on the clique — the clique shadow of K6-freeness. -/
theorem no_clique_six_of_hom [DecidableEq W] {G : Graph V} {H : Graph W} {f : V → W}
    (hf : IsHom G H f) (hH : ∀ t : Finset W, IsClique H t → t.card ≤ 5)
    {s : Finset V} (hs : IsClique G s) : s.card ≤ 5 := by
  have himg : IsClique H (s.image f) := by
    intro a b ha hb hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hf u v (hs u v hu hv (fun h => hne (by rw [h])))
  have hcard : (s.image f).card = s.card :=
    Finset.card_image_of_injOn (injOn_of_clique hf hs)
  rw [← hcard]; exact hH _ himg

/-- Branch-set shadow of a K6 minor: six nonempty pairwise
disjoint branch sets, pairwise joined by an edge. -/
def HasK6BranchSets (G : Graph V) (B : Fin 6 → Finset V) : Prop :=
  (∀ i, (B i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.adj u v)

/-- Six disjoint nonempty branch sets need at least six vertices. -/
theorem six_le_card_of_branchSets [Fintype V] {G : Graph V} {B : Fin 6 → Finset V}
    (hB : HasK6BranchSets G B) : 6 ≤ Fintype.card V := by
  obtain ⟨hne, hdisj, -⟩ := hB
  have hsum : ∑ i, (B i).card ≤ Fintype.card V := by
    have hdisj' : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).Pairwise (Function.onFun Disjoint B) :=
      fun i _ j _ hij => hdisj i j hij
    rw [← Finset.card_biUnion hdisj']
    exact Finset.card_le_univ _
  have hge : (6 : ℕ) ≤ ∑ i, (B i).card := by
    have : ∑ _i : Fin 6, 1 ≤ ∑ i, (B i).card :=
      Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hne i)
    simpa using this
  exact le_trans hge hsum

/-- Singleton branch sets from a 6-clique give a K6 branch-set
minor shadow. -/
theorem branchSets_of_clique {G : Graph V} {s : Finset V}
    (hs : IsClique G s) (hcard : s.card = 6) :
    ∃ B : Fin 6 → Finset V, HasK6BranchSets G B := by
  let e := Finset.equivFinOfCardEq hcard
  let a : Fin 6 → V := fun i => ((e.symm i : s) : V)
  have ha_mem : ∀ i, a i ∈ s := fun i => (e.symm i).2
  have ha_inj : Function.Injective a := by
    intro i j h
    have hsub : e.symm i = e.symm j := Subtype.ext h
    have := congrArg e hsub
    simpa using this
  refine ⟨fun i => {a i}, fun i => ⟨a i, Finset.mem_singleton_self (a i)⟩, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_singleton]
    exact fun h => hij (ha_inj h)
  · intro i j hij
    exact ⟨a i, Finset.mem_singleton_self (a i), a j, Finset.mem_singleton_self (a j),
      hs _ _ (ha_mem i) (ha_mem j) (fun h => hij (ha_inj h))⟩

/-- Homomorphism count, as a cardinal of the subtype of homs. -/
noncomputable def homCount [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) : ℕ :=
  Fintype.card {f : V → W // IsHom G H f}

/-- Homomorphism counts are at most the number of all maps. -/
theorem homCount_le [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) :
    homCount G H ≤ Fintype.card W ^ Fintype.card V := by
  unfold homCount
  have h := Fintype.card_le_of_injective
    (fun f : {f : V → W // IsHom G H f} => f.1) Subtype.val_injective
  simpa [Fintype.card_fun] using h

/-- Every map out of an edgeless graph is a homomorphism, so the
count is exactly all maps. -/
theorem homCount_edgeless [Fintype V] [Fintype W] (H : Graph W) :
    homCount (edgeless V) H = Fintype.card W ^ Fintype.card V := by
  unfold homCount
  have e : {f : V → W // IsHom (edgeless V) H f} ≃ (V → W) :=
    { toFun := Subtype.val
      invFun := fun f => ⟨f, isHom_edgeless H f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun]

/-- Profile equality: same homomorphism counts from every test
graph in a family.  Reflexive, symmetric, transitive basics. -/
def ProfileEq [Fintype V] [Fintype W] {ι : Type*} (F : ι → Graph V) (G H : Graph W) : Prop :=
  ∀ i, homCount (F i) G = homCount (F i) H

theorem profileEq_refl [Fintype V] [Fintype W] {ι : Type*} (F : ι → Graph V) (G : Graph W) :
    ProfileEq F G G := fun _ => rfl

theorem profileEq_symm [Fintype V] [Fintype W] {ι : Type*} {F : ι → Graph V} {G H : Graph W}
    (h : ProfileEq F G H) : ProfileEq F H G := fun i => (h i).symm

theorem profileEq_trans [Fintype V] [Fintype W] {ι : Type*} {F : ι → Graph V} {G H K : Graph W}
    (h₁ : ProfileEq F G H) (h₂ : ProfileEq F H K) :
    ProfileEq F G K := fun i => (h₁ i).trans (h₂ i)

/-- Enlarging the test family only refines profile equality. -/
theorem profileEq_mono [Fintype V] [Fintype W] {ι : Type*} {F : ι → Graph V} {G H : Graph W}
    (h : ProfileEq F G H) (s : Set ι) :
    ∀ i ∈ s, homCount (F i) G = homCount (F i) H :=
  fun i _ => h i

/-- Scale arithmetic: six branch sets / a 6-clique is the first
size beyond the t ≤ 5 closed cases in the catalogue. -/
theorem scale_window : 5 < 6 ∧ 6 ≤ 6 := ⟨by norm_num, le_rfl⟩

theorem main_subcase [Fintype V] (G : Graph V) :
    IsHom G G id ∧ homCount (edgeless V) G =
      Fintype.card V ^ Fintype.card V :=
  ⟨isHom_id G, homCount_edgeless G⟩

#print axioms isHom_comp
#print axioms injOn_of_clique
#print axioms card_clique_le
#print axioms no_clique_six_of_hom
#print axioms six_le_card_of_branchSets
#print axioms branchSets_of_clique
#print axioms homCount_le
#print axioms homCount_edgeless
#print axioms profileEq_trans
#print axioms main_subcase

end K6Hom
