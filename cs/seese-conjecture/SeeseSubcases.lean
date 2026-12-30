import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `seese-conjecture` (does a decidable MSO
theory force bounded clique-width? Catalogue known: true under the
stronger C2MSO hypothesis, true for sparse classes, MSO2 version
proved by Seese).

Own explicit definitions only: labelled graphs as a symmetric
irreflexive adjacency relation with a label function into `Fin k`,
the clique-width operations of disjoint union, label join and
relabelling in shadow form, neighbourhood-profile counting across a
cut (`2^k` profiles), and finite MSO-type counting shadows (`2^q`
truth patterns for `q` sentences, `2^n` subset assignments).  The
posed target is untouched: no MSO theory is formalised, no
decidability hypothesis is used, and no clique-width bound is
derived from one.
-/

namespace SeeseSubcases

variable {V : Type*} {k : ℕ}

/-- A labelled graph in shadow form: symmetric irreflexive adjacency
plus a label in `Fin k` for each vertex. -/
structure LabelledGraph (V : Type*) (k : ℕ) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ v, ¬ adj v v
  label : V → Fin k

/-- Disjoint union shadow on a sum type: no edges across the parts. -/
def unionAdj {W : Type*} (a : V → V → Prop) (b : W → W → Prop) :
    V ⊕ W → V ⊕ W → Prop
  | Sum.inl u, Sum.inl v => a u v
  | Sum.inr u, Sum.inr v => b u v
  | _, _ => False

theorem unionAdj_inl_inr {W : Type*} (a : V → V → Prop)
    (b : W → W → Prop) (u : V) (v : W) :
    ¬ unionAdj a b (Sum.inl u) (Sum.inr v) := by
  simp [unionAdj]

theorem unionAdj_inl {W : Type*} (a : V → V → Prop)
    (b : W → W → Prop) (u v : V) :
    unionAdj a b (Sum.inl u) (Sum.inl v) ↔ a u v := Iff.rfl

/-- Label join shadow: add every edge between label classes `i` and
`j` (for distinct vertices), keeping existing edges. -/
def joinAdj (G : LabelledGraph V k) (i j : Fin k) : V → V → Prop :=
  fun u v => G.adj u v ∨
    (u ≠ v ∧ ((G.label u = i ∧ G.label v = j) ∨
      (G.label u = j ∧ G.label v = i)))

theorem joinAdj_of_label (G : LabelledGraph V k) {i j : Fin k}
    {u v : V} (huv : u ≠ v) (hu : G.label u = i)
    (hv : G.label v = j) : joinAdj G i j u v :=
  Or.inr ⟨huv, Or.inl ⟨hu, hv⟩⟩

theorem joinAdj_mono (G : LabelledGraph V k) (i j : Fin k)
    {u v : V} (h : G.adj u v) : joinAdj G i j u v := Or.inl h

theorem joinAdj_symm (G : LabelledGraph V k) (i j : Fin k)
    {u v : V} (h : joinAdj G i j u v) : joinAdj G i j v u := by
  rcases h with h | ⟨huv, hlab⟩
  · exact Or.inl (G.symm u v h)
  · refine Or.inr ⟨Ne.symm huv, ?_⟩
    rcases hlab with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu⟩

theorem joinAdj_irrefl (G : LabelledGraph V k) (i j : Fin k)
    (v : V) : ¬ joinAdj G i j v v := by
  rintro (h | ⟨hvv, -⟩)
  · exact G.irrefl v h
  · exact hvv rfl

theorem joinAdj_idempotent (G : LabelledGraph V k) (i j : Fin k)
    (u v : V) :
    joinAdj ⟨joinAdj G i j, fun _a _b h => joinAdj_symm G i j h,
      joinAdj_irrefl G i j, G.label⟩ i j u v ↔
      joinAdj G i j u v := by
  constructor
  · rintro (h | ⟨huv, hlab⟩)
    · exact h
    · exact Or.inr ⟨huv, hlab⟩
  · exact Or.inl

/-- Relabelling shadow: compose the label function with a map on
labels; adjacency is unchanged. -/
def relabel (G : LabelledGraph V k) {m : ℕ} (f : Fin k → Fin m) :
    LabelledGraph V m where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl
  label := f ∘ G.label

theorem relabel_adj (G : LabelledGraph V k) {m : ℕ}
    (f : Fin k → Fin m) (u v : V) :
    (relabel G f).adj u v ↔ G.adj u v := Iff.rfl

theorem relabel_label (G : LabelledGraph V k) {m : ℕ}
    (f : Fin k → Fin m) (v : V) :
    (relabel G f).label v = f (G.label v) := rfl

/-- Vertices sharing a label after an injective relabelling already
shared it before. -/
theorem label_eq_of_relabel_eq (G : LabelledGraph V k) {m : ℕ}
    {f : Fin k → Fin m} (hf : Function.Injective f) {u v : V}
    (h : (relabel G f).label u = (relabel G f).label v) :
    G.label u = G.label v := hf h

/-- Label classes partition the vertex set: class sizes sum to the
number of vertices. -/
theorem sum_label_class_card [Fintype V] [DecidableEq V] (G : LabelledGraph V k) :
    ∑ i : Fin k, (Finset.univ.filter (fun v => G.label v = i)).card =
      Fintype.card V := by
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun v _ => Finset.mem_univ (G.label v))).symm

/-- Some label class is large when labels are few: `n ≤ k * max`. -/
theorem card_le_mul_max_label_class [Fintype V] [DecidableEq V]
    (G : LabelledGraph V k) (hk : 0 < k) :
    ∃ i : Fin k, Fintype.card V ≤
      k * (Finset.univ.filter (fun v => G.label v = i)).card := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => (Finset.univ.filter (fun v => G.label v = i)).card)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  calc Fintype.card V
      = ∑ j : Fin k,
          (Finset.univ.filter (fun v => G.label v = j)).card :=
        (sum_label_class_card G).symm
    _ ≤ ∑ _j : Fin k,
          (Finset.univ.filter (fun v => G.label v = i)).card :=
        Finset.sum_le_sum (fun j _ => hi j (Finset.mem_univ j))
    _ = k * (Finset.univ.filter (fun v => G.label v = i)).card := by
        simp

/-- Neighbourhood profile of a vertex across a cut, as the set of
labels it is adjacent to on the other side: a subset of `Fin k`. -/
noncomputable def profile (G : LabelledGraph V k) (S : Finset V) (v : V) :
    Finset (Fin k) := by
  classical
  exact (S.filter (fun w => G.adj v w)).image G.label

theorem card_profile_le (G : LabelledGraph V k) (S : Finset V)
    (v : V) : (profile G S v).card ≤ k := by
  have h := Finset.card_le_univ (profile G S v)
  simpa using h

/-- There are at most `2^k` neighbourhood profiles: the profile map
lands in the powerset of `Fin k`. -/
theorem card_profiles_le [Fintype V] [DecidableEq V] (G : LabelledGraph V k) (S : Finset V) :
    (Finset.univ.image (profile G S)).card ≤ 2 ^ k := by
  calc (Finset.univ.image (profile G S)).card
      ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ k := by simp

/-- Pigeonhole shadow: more than `2^k` vertices force two distinct
vertices with the same neighbourhood profile across any cut. -/
theorem exists_same_profile [Fintype V] [DecidableEq V] (G : LabelledGraph V k) (S : Finset V)
    (h : 2 ^ k < Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ profile G S u = profile G S v := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (profile G S) := by
    intro u v huv
    by_contra hne
    exact hcon u v hne huv
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard
  omega

/-- Counting shadows: labellings, subset assignments (one MSO set
variable), and truth patterns for `q` sentences. -/
theorem card_labellings (n k : ℕ) :
    Fintype.card (Fin n → Fin k) = k ^ n := by simp

theorem card_subsets (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by simp

theorem card_truth_patterns (q : ℕ) :
    Fintype.card (Fin q → Bool) = 2 ^ q := by simp

/-- Finitely many truth patterns: more graphs than patterns force
two graphs agreeing on all `q` sentences (type pigeonhole). -/
theorem exists_same_type {α : Type*} [Fintype α] {q : ℕ}
    (typeOf : α → (Fin q → Bool)) (h : 2 ^ q < Fintype.card α) :
    ∃ a b : α, a ≠ b ∧ typeOf a = typeOf b := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective typeOf := by
    intro a b hab
    by_contra hne
    exact hcon a b hne hab
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard
  omega

/-- Complement shadow: non-adjacency between distinct vertices;
complementing twice restores adjacency. -/
def complAdj (G : LabelledGraph V k) : V → V → Prop :=
  fun u v => u ≠ v ∧ ¬ G.adj u v

theorem complAdj_symm (G : LabelledGraph V k) {u v : V}
    (h : complAdj G u v) : complAdj G v u :=
  ⟨Ne.symm h.1, fun h' => h.2 (G.symm v u h')⟩

theorem not_complAdj_self (G : LabelledGraph V k) (v : V) :
    ¬ complAdj G v v := fun h => h.1 rfl

theorem adj_or_complAdj (G : LabelledGraph V k) {u v : V}
    (huv : u ≠ v) : G.adj u v ∨ complAdj G u v := by
  by_cases h : G.adj u v
  · exact Or.inl h
  · exact Or.inr ⟨huv, h⟩

/-- A clique and an independent set meet in at most one vertex. -/
theorem card_inter_le_one_of_clique_independent [DecidableEq V]
    (G : LabelledGraph V k) (C I : Finset V)
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v)
    (hI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.adj u v) :
    (C ∩ I).card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_inter] at hu hv
  exact hI u hu.2 v hv.2 huv (hC u hu.1 v hv.1 huv)

/-- Two labels suffice to build a clique by repeated joins, in
shadow form: joining the two classes of a 2-labelled edgeless graph
makes every cross pair adjacent. -/
theorem join_two_labels_cross (G : LabelledGraph V 2) {u v : V}
    (huv : u ≠ v) (hu : G.label u = 0) (hv : G.label v = 1) :
    joinAdj G 0 1 u v :=
  joinAdj_of_label G huv hu hv

theorem main_subcase [Fintype V] [DecidableEq V] (G : LabelledGraph V k) (S : Finset V) :
    (Finset.univ.image (profile G S)).card ≤ 2 ^ k ∧
    (∀ u v : V, u ≠ v →
      G.adj u v ∨ complAdj G u v) ∧
    ∑ i : Fin k,
      (Finset.univ.filter (fun v => G.label v = i)).card =
      Fintype.card V :=
  ⟨card_profiles_le G S, fun _u _v huv => adj_or_complAdj G huv,
    sum_label_class_card G⟩

#print axioms unionAdj_inl_inr
#print axioms joinAdj_of_label
#print axioms joinAdj_symm
#print axioms joinAdj_irrefl
#print axioms joinAdj_idempotent
#print axioms relabel_adj
#print axioms label_eq_of_relabel_eq
#print axioms sum_label_class_card
#print axioms card_le_mul_max_label_class
#print axioms card_profiles_le
#print axioms exists_same_profile
#print axioms card_labellings
#print axioms card_truth_patterns
#print axioms exists_same_type
#print axioms complAdj_symm
#print axioms adj_or_complAdj
#print axioms card_inter_le_one_of_clique_independent
#print axioms main_subcase

end SeeseSubcases
