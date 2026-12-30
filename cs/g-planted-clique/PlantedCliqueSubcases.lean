import Mathlib.Tactic

/-!
# g-planted-clique — subcases (explicitly non-progress)

Stated problem: the planted clique conjecture — no polynomial-time
algorithm recovers (or detects) a clique of size `k = o(√n)` planted
in `G(n, 1/2)`.  Own explicit definitions below; not claimed as a
proof of the posed target.  No algorithm, running time, probability,
or lower bound is formalised; only elementary shadows of planting a
clique: the planted set becomes a clique, degrees inside it gain at
least the planted neighbours, and a strict degree separation would
identify it.

Genuine attempt (side probe, planted119_search.py, not formalised):
degree-threshold, spectral (centred adjacency power iteration) and
greedy recovery on `G(n,1/2)` with a planted `k`-clique, 30 trials
each.  At `n = 400` spectral top-`k` overlap was `0.05`/`0.11` at
`k/√n = 0.5`/`1.0`, jumping to `0.92` at `1.5` and `1.00` at `2.0`;
degree overlap stayed below `0.87` even at `k/√n = 3`.  Exact clique
numbers at `n = 16` averaged `4.65` unplanted and `5.45` with a
planted `5`-clique.  The expected number of `k`-cliques in
`G(n,1/2)` drops below `1` at `k = 10`/`16`/`22` for
`n = 100`/`1000`/`10000`, far below `√n`.  No sub-`√n` recovery
method and no lower bound was found.
-/

namespace PlantedClique

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A clique in a (not assumed symmetric) adjacency relation. -/
def IsClique (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v

/-- An independent set in an adjacency relation. -/
def IsIndependent (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj u v

/-- Planting a clique on `P`: add every edge inside `P`. -/
def plant (adj : α → α → Prop) (P : Finset α) : α → α → Prop :=
  fun u v => adj u v ∨ (u ∈ P ∧ v ∈ P ∧ u ≠ v)

instance (adj : α → α → Prop) [DecidableRel adj] (P : Finset α) :
    DecidableRel (plant adj P) :=
  fun u v => inferInstanceAs (Decidable (adj u v ∨ (u ∈ P ∧ v ∈ P ∧ u ≠ v)))

/-- Degree, for a decidable adjacency relation. -/
def degree (adj : α → α → Prop) [DecidableRel adj] (u : α) : ℕ :=
  (Finset.univ.filter (adj u)).card

omit [DecidableEq α] [Fintype α] in
theorem clique_empty (adj : α → α → Prop) : IsClique adj ∅ := by
  intro u hu; simp at hu

omit [DecidableEq α] [Fintype α] in
theorem clique_singleton (adj : α → α → Prop) (u : α) :
    IsClique adj {u} := by
  intro a ha b hb hab
  simp at ha hb; exact absurd (ha.trans hb.symm) hab

omit [DecidableEq α] [Fintype α] in
theorem clique_subset {adj : α → α → Prop} {S T : Finset α}
    (hS : IsClique adj S) (hTS : T ⊆ S) : IsClique adj T :=
  fun u hu v hv => hS u (hTS hu) v (hTS hv)

omit [Fintype α] in
theorem clique_pair {adj : α → α → Prop} {u v : α} (h : u ≠ v) :
    IsClique adj {u, v} ↔ adj u v ∧ adj v u := by
  constructor
  · intro hc
    exact ⟨hc u (by simp) v (by simp) h,
      hc v (by simp) u (by simp) (Ne.symm h)⟩
  · rintro ⟨h1, h2⟩ a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · exact absurd rfl hab

omit [DecidableEq α] [Fintype α] in
theorem planted_isClique (adj : α → α → Prop) (P : Finset α) :
    IsClique (plant adj P) P :=
  fun _u hu _v hv huv => Or.inr ⟨hu, hv, huv⟩

omit [DecidableEq α] [Fintype α] in
theorem plant_mono {adj : α → α → Prop} {P : Finset α} {u v : α}
    (h : adj u v) : plant adj P u v := Or.inl h

omit [DecidableEq α] [Fintype α] in
theorem clique_mono {adj adj' : α → α → Prop} {S : Finset α}
    (h : ∀ u v, adj u v → adj' u v) (hS : IsClique adj S) :
    IsClique adj' S :=
  fun u hu v hv huv => h u v (hS u hu v hv huv)

omit [DecidableEq α] [Fintype α] in
theorem independent_compl_clique {adj : α → α → Prop} {S : Finset α} :
    IsIndependent adj S ↔
      IsClique (fun u v => u ≠ v ∧ ¬ adj u v) S := by
  constructor
  · intro h u hu v hv huv; exact ⟨huv, h u hu v hv huv⟩
  · intro h u hu v hv huv; exact (h u hu v hv huv).2

omit [Fintype α] in
theorem card_inter_le_one {adj : α → α → Prop} {S T : Finset α}
    (hS : IsClique adj S) (hT : IsIndependent adj T) :
    (S ∩ T).card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_inter] at hu hv
  exact hT u hu.2 v hv.2 huv (hS u hu.1 v hv.1 huv)

theorem degree_plant_ge (adj : α → α → Prop) [DecidableRel adj]
    (P : Finset α) (u : α) :
    degree adj u ≤ degree (plant adj P) u := by
  unfold degree
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact Or.inl hv

theorem degree_plant_mem_ge (adj : α → α → Prop) [DecidableRel adj]
    {P : Finset α} {u : α} (hu : u ∈ P) :
    P.card - 1 ≤ degree (plant adj P) u := by
  have hsub : P.erase u ⊆
      Finset.univ.filter (plant adj P u) := by
    intro v hv
    simp only [Finset.mem_erase] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨hu, hv.2, Ne.symm hv.1⟩
  calc P.card - 1 = (P.erase u).card := by
        rw [Finset.card_erase_of_mem hu]
    _ ≤ degree (plant adj P) u := Finset.card_le_card hsub

theorem sum_degree_clique_ge (adj : α → α → Prop) [DecidableRel adj]
    {S : Finset α} (hS : IsClique adj S) :
    S.card * (S.card - 1) ≤ ∑ u ∈ S, degree adj u := by
  have h : ∀ u ∈ S, S.card - 1 ≤ degree adj u := by
    intro u hu
    have hsub : S.erase u ⊆ Finset.univ.filter (adj u) := by
      intro v hv
      simp only [Finset.mem_erase] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS u hu v hv.2 (Ne.symm hv.1)
    calc S.card - 1 = (S.erase u).card := by
          rw [Finset.card_erase_of_mem hu]
      _ ≤ degree adj u := Finset.card_le_card hsub
  calc S.card * (S.card - 1) = ∑ _u ∈ S, (S.card - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ S, degree adj u := Finset.sum_le_sum h

/-- Strict degree separation identifies the planted set: no outside
vertex reaches the degree of any inside vertex. -/
theorem degree_separation {adj : α → α → Prop} [DecidableRel adj]
    {P : Finset α}
    (h : ∀ u ∈ P, ∀ v ∉ P, degree adj v < degree adj u)
    {u v : α} (hu : u ∈ P) (hv : degree adj u ≤ degree adj v) :
    v ∈ P := by
  by_contra hvP
  exact absurd hv (not_le.mpr (h u hu v hvP))

omit [DecidableEq α] [Fintype α] in
theorem card_powersetCard (S : Finset α) (k : ℕ) :
    (S.powersetCard k).card = Nat.choose S.card k :=
  Finset.card_powersetCard k S

theorem main_subcase (adj : α → α → Prop) [DecidableRel adj]
    (P : Finset α) :
    IsClique (plant adj P) P ∧
      (∀ u, degree adj u ≤ degree (plant adj P) u) ∧
      (∀ u ∈ P, P.card - 1 ≤ degree (plant adj P) u) ∧
      P.card * (P.card - 1) ≤
        ∑ u ∈ P, degree (plant adj P) u :=
  ⟨planted_isClique adj P, degree_plant_ge adj P,
    fun _u hu => degree_plant_mem_ge adj hu,
    sum_degree_clique_ge _ (planted_isClique adj P)⟩

#print axioms clique_empty
#print axioms clique_singleton
#print axioms clique_subset
#print axioms clique_pair
#print axioms planted_isClique
#print axioms plant_mono
#print axioms clique_mono
#print axioms independent_compl_clique
#print axioms card_inter_le_one
#print axioms degree_plant_ge
#print axioms degree_plant_mem_ge
#print axioms sum_degree_clique_ge
#print axioms degree_separation
#print axioms card_powersetCard
#print axioms main_subcase

end PlantedClique
