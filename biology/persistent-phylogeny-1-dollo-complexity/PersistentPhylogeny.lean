import Mathlib.Tactic

/-!
# 1-Dollo (persistent) phylogeny: laminar gain/loss model, exact subcases

Iteration 45, Left to Solve biology problem
`persistent-phylogeny-1-dollo-complexity`.

Honest scope: this file does **not** decide whether the 1-Dollo
decision problem is in P or NP-complete, and gives no algorithm or
hardness result.  It is explicitly non-progress against that open
problem.  It formalises the exact combinatorial content of a
realisation: in any rooted tree, the leaf set below the unique gain
node of a character and the leaf set below its at most one loss node
are clades, hence all gain and loss leaf sets are jointly laminar,
and the support (rows containing the character) is the gain set minus
the loss set.  We take that jointly-laminar gain/loss description as
the model and prove exact subcases:

1. `realizable_two`: every matrix with at most two characters is
   realisable (explicit gain/loss sets), so no obstruction can
   involve only two characters.
2. `realizable_of_laminar` / `laminar_of_zero_loss`: zero-loss
   (perfect phylogeny) realisability is exactly laminarity of the
   supports.
3. Closure properties: restricting to a subfamily of characters,
   relabelling rows, and adjoining a constant (empty or full)
   character preserve realisability.
4. `realizable_compl_singleton`: the supports `univ \ {c}` are
   realisable with one loss each although (for three characters)
   they are not laminar, so one loss genuinely adds power
   (`not_laminar_three`).
5. Boundary characters: full support forces gain `univ` and empty
   loss; empty support forces loss = gain, in any realisation.
-/

namespace Persistent45

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype α]

/-- A family of finsets is laminar if any two members are disjoint
or nested.  Clades of a rooted tree form a laminar family. -/
def Laminar (F : ι → Finset α) : Prop :=
  ∀ i j, Disjoint (F i) (F j) ∨ F i ⊆ F j ∨ F j ⊆ F i

/-- 1-Dollo realisability of supports `S : ι → Finset α` in the
jointly-laminar gain/loss model: there are gain sets `G` and loss
sets `L`, jointly laminar (all `2|ι|` sets pairwise disjoint or
nested, as clades of one rooted tree must be), with `L i ⊆ G i` and
support `S i = G i \ L i` (gained once, lost at most once). -/
def Realizable (S : ι → Finset α) : Prop :=
  ∃ G L : ι → Finset α,
    Laminar (Sum.elim G L) ∧ ∀ i, L i ⊆ G i ∧ S i = G i \ L i

/-- In any realisation the gain sets alone are laminar. -/
theorem laminar_gain {S : ι → Finset α} (h : Realizable S) :
    ∃ G L : ι → Finset α, Laminar G ∧ Laminar L ∧
      ∀ i, L i ⊆ G i ∧ S i = G i \ L i := by
  obtain ⟨G, L, hlam, hGL⟩ := h
  refine ⟨G, L, fun i j => hlam (Sum.inl i) (Sum.inl j),
    fun i j => hlam (Sum.inr i) (Sum.inr j), hGL⟩

/-- Restricting to a subfamily of characters preserves
realisability. -/
theorem realizable_comp {S : ι → Finset α} {κ : Type*} (f : κ → ι)
    (h : Realizable S) : Realizable (S ∘ f) := by
  obtain ⟨G, L, hlam, hGL⟩ := h
  refine ⟨G ∘ f, L ∘ f, ?_, fun i => hGL (f i)⟩
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hlam (Sum.inl (f i)) (Sum.inl (f j))
  · exact hlam (Sum.inl (f i)) (Sum.inr (f j))
  · exact hlam (Sum.inr (f i)) (Sum.inl (f j))
  · exact hlam (Sum.inr (f i)) (Sum.inr (f j))

/-- Relabelling rows by a bijection preserves realisability. -/
theorem realizable_image {β : Type*} [DecidableEq β] [Fintype β]
    (e : α ≃ β) {S : ι → Finset α} (h : Realizable S) :
    Realizable (fun i => (S i).image e) := by
  obtain ⟨G, L, hlam, hGL⟩ := h
  refine ⟨fun i => (G i).image e, fun i => (L i).image e, ?_, ?_⟩
  · intro i j
    have key : ∀ A B : Finset α,
        Disjoint A B ∨ A ⊆ B ∨ B ⊆ A →
        Disjoint (A.image e) (B.image e) ∨ A.image e ⊆ B.image e ∨
          B.image e ⊆ A.image e := by
      intro A B hAB
      rcases hAB with hd | hs | hs
      · left
        rw [Finset.disjoint_left] at hd ⊢
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨a, ha, rfl⟩ := hx1
        obtain ⟨b, hb, hba⟩ := hx2
        exact hd ha (e.injective hba ▸ hb)
      · exact Or.inr (Or.inl (Finset.image_subset_image hs))
      · exact Or.inr (Or.inr (Finset.image_subset_image hs))
    rcases i with i | i <;> rcases j with j | j
    · exact key _ _ (hlam (Sum.inl i) (Sum.inl j))
    · exact key _ _ (hlam (Sum.inl i) (Sum.inr j))
    · exact key _ _ (hlam (Sum.inr i) (Sum.inl j))
    · exact key _ _ (hlam (Sum.inr i) (Sum.inr j))
  · intro i
    obtain ⟨hsub, hSeq⟩ := hGL i
    constructor
    · exact Finset.image_subset_image hsub
    · show (S i).image e = (G i).image e \ (L i).image e
      rw [hSeq]
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨a, ⟨haG, haL⟩, rfl⟩
        refine ⟨⟨a, haG, rfl⟩, ?_⟩
        rintro ⟨b, hbL, hba⟩
        exact haL (e.injective hba ▸ hbL)
      · rintro ⟨⟨a, haG, rfl⟩, hnot⟩
        exact ⟨a, ⟨haG, fun haL => hnot ⟨a, haL, rfl⟩⟩, rfl⟩

/-- Adjoining a constant character (empty or full support)
preserves realisability. -/
theorem realizable_option_const {S : ι → Finset α} (h : Realizable S)
    (c : Finset α) (hc : c = ∅ ∨ c = univ) :
    Realizable (fun o => match o with | none => c | some i => S i) := by
  obtain ⟨G, L, hlam, hGL⟩ := h
  have hpair_c : ∀ A : Finset α,
      Disjoint c A ∨ c ⊆ A ∨ A ⊆ c := by
    intro A
    rcases hc with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Finset.subset_univ A))
  have hpair_c' : ∀ A : Finset α,
      Disjoint A c ∨ A ⊆ c ∨ c ⊆ A := by
    intro A
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inr (Finset.empty_subset A))
    · exact Or.inr (Or.inl (Finset.subset_univ A))
  refine ⟨fun o => match o with | none => c | some i => G i,
    fun o => match o with | none => ∅ | some i => L i, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases i with _ | i <;>
      rcases j with j | j <;> rcases j with _ | j 
    · exact Or.inr (Or.inl (Subset.refl c))
    · exact hpair_c (G j)
    · exact hpair_c ∅
    · exact hpair_c (L j)
    · exact hpair_c' (G i)
    · exact hlam (Sum.inl i) (Sum.inl j)
    · exact Or.inr (Or.inr (Finset.empty_subset _))
    · exact hlam (Sum.inl i) (Sum.inr j)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (Subset.refl ∅))
    · exact Or.inl (by simp)
    · exact hpair_c' (L i)
    · exact hlam (Sum.inr i) (Sum.inl j)
    · exact Or.inr (Or.inr (Finset.empty_subset _))
    · exact hlam (Sum.inr i) (Sum.inr j)
  · intro i
    rcases i with _ | i
    · exact ⟨Finset.empty_subset c, by simp⟩
    · exact hGL i

/-- Every single character is realisable: gain everywhere, lose on
the complement of the support. -/
theorem realizable_one (S : Fin 1 → Finset α) : Realizable S := by
  refine ⟨fun _ => univ, fun i => univ \ S i, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact Or.inr (Or.inl (Subset.refl _))
    · exact Or.inr (Or.inr (Finset.subset_univ _))
    · exact Or.inr (Or.inl (Finset.subset_univ _))
    · fin_cases i <;> fin_cases j
      exact Or.inr (Or.inl (Subset.refl _))
  · intro i
    constructor
    · exact Finset.sdiff_subset
    · ext x
      simp [and_comm]

/-- Every pair of characters is realisable, with no restriction on
the two supports: gain both on `S 0 ∪ S 1`, lose each exactly where
only the other is present.  Hence no 1-Dollo obstruction involves
only two characters. -/
theorem realizable_two (S : Fin 2 → Finset α) : Realizable S := by
  refine ⟨fun _ => S 0 ∪ S 1, ![S 1 \ S 0, S 0 \ S 1], ?_, ?_⟩
  · intro i j
    have hdisj : Disjoint (S 1 \ S 0) (S 0 \ S 1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff] at hx1 hx2
      exact hx1.2 hx2.1
    rcases i with i | i <;> rcases j with j | j
    · exact Or.inr (Or.inl (Subset.refl _))
    · fin_cases j
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        exact Or.inr (Or.inr (Finset.sdiff_subset.trans Finset.subset_union_right))
      · simp only [Sum.elim_inr, Matrix.cons_val_one, Matrix.head_cons]
        exact Or.inr (Or.inr (Finset.sdiff_subset.trans Finset.subset_union_left))
    · fin_cases i
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        exact Or.inr (Or.inl (Finset.sdiff_subset.trans Finset.subset_union_right))
      · simp only [Sum.elim_inr, Matrix.cons_val_one, Matrix.head_cons]
        exact Or.inr (Or.inl (Finset.sdiff_subset.trans Finset.subset_union_left))
    · fin_cases i <;> fin_cases j <;>
        simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
      · exact Or.inr (Or.inl (Subset.refl _))
      · exact Or.inl hdisj
      · exact Or.inl hdisj.symm
      · exact Or.inr (Or.inl (Subset.refl _))
  · intro i
    fin_cases i
    · constructor
      · change S 1 \ S 0 ⊆ S 0 ∪ S 1
        exact Finset.sdiff_subset.trans Finset.subset_union_right
      · ext x
        change x ∈ S 0 ↔ x ∈ (S 0 ∪ S 1) \ (S 1 \ S 0)
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
    · constructor
      · change S 0 \ S 1 ⊆ S 0 ∪ S 1
        exact Finset.sdiff_subset.trans Finset.subset_union_left
      · ext x
        change x ∈ S 1 ↔ x ∈ (S 0 ∪ S 1) \ (S 0 \ S 1)
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto

/-- Laminar supports are realisable with no losses at all
(perfect phylogeny). -/
theorem realizable_of_laminar {S : ι → Finset α} (h : Laminar S) :
    Realizable S := by
  refine ⟨S, fun _ => ∅, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact h i j
    · exact Or.inr (Or.inr (Finset.empty_subset _))
    · exact Or.inr (Or.inl (Finset.empty_subset _))
    · exact Or.inr (Or.inl (Subset.refl _))
  · intro i
    exact ⟨Finset.empty_subset _, by simp⟩

/-- Conversely, a zero-loss realisation forces the supports to be
laminar: perfect-phylogeny realisability is exactly laminarity. -/
theorem laminar_of_zero_loss {S G : ι → Finset α}
    (hlam : Laminar (Sum.elim G (fun _ : ι => (∅ : Finset α))))
    (hSeq : ∀ i, S i = G i) : Laminar S := by
  intro i j
  rw [hSeq i, hSeq j]
  exact hlam (Sum.inl i) (Sum.inl j)

/-- The supports `univ \ {c}` (rows indexed by the characters
themselves) are realisable: gain everywhere, lose at the single
row `c`. -/
theorem realizable_compl_singleton :
    Realizable (fun c : α => univ \ {c}) := by
  refine ⟨fun _ => univ, fun c => {c}, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact Or.inr (Or.inl (Subset.refl _))
    · exact Or.inr (Or.inr (Finset.subset_univ _))
    · exact Or.inr (Or.inl (Finset.subset_univ _))
    · by_cases hij : i = j
      · subst hij; exact Or.inr (Or.inl (Subset.refl _))
      · left
        show Disjoint ({i} : Finset α) {j}
        simp [Finset.disjoint_singleton, hij]
  · intro c
    constructor
    · exact Finset.subset_univ _
    · ext x
      simp [eq_comm]

/-- For three characters those supports are not laminar, so the
example above genuinely needs its one loss per character:
zero-loss realisability is strictly weaker. -/
theorem not_laminar_three :
    ¬ Laminar (fun c : Fin 3 => univ \ {c}) := by
  intro h
  rcases h 0 1 with hd | hs | hs
  · rw [Finset.disjoint_left] at hd
    exact hd (by decide : (2 : Fin 3) ∈ univ \ {(0 : Fin 3)})
      (by decide)
  · exact (by decide : ¬ ((univ \ {(0 : Fin 3)}) ⊆ univ \ {(1 : Fin 3)})) hs
  · exact (by decide : ¬ ((univ \ {(1 : Fin 3)}) ⊆ univ \ {(0 : Fin 3)})) hs

/-- A character present in every row forces, in any realisation,
gain `univ` and empty loss. -/
theorem full_support_forces {S G L : ι → Finset α} (i : ι)
    (hsub : L i ⊆ G i) (hSeq : S i = G i \ L i) (hfull : S i = univ) :
    G i = univ ∧ L i = ∅ := by
  have h1 : univ ⊆ G i := by
    rw [← hfull, hSeq]; exact Finset.sdiff_subset
  have hG : G i = univ := Finset.Subset.antisymm (Finset.subset_univ _) h1
  refine ⟨hG, ?_⟩
  rw [hG] at hSeq
  rw [hfull] at hSeq
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have : x ∈ univ \ L i := by rw [← hSeq]; exact Finset.mem_univ x
  exact (Finset.mem_sdiff.mp this).2 hx

/-- A character present in no row forces, in any realisation,
loss = gain. -/
theorem empty_support_forces {S G L : ι → Finset α} (i : ι)
    (hsub : L i ⊆ G i) (hSeq : S i = G i \ L i) (hempty : S i = ∅) :
    L i = G i := by
  apply Finset.Subset.antisymm hsub
  intro x hx
  by_contra hxL
  have hmem : x ∈ G i \ L i := Finset.mem_sdiff.mpr ⟨hx, hxL⟩
  rw [← hSeq, hempty] at hmem
  exact Finset.notMem_empty x hmem

end Persistent45

#print axioms Persistent45.laminar_gain
#print axioms Persistent45.realizable_comp
#print axioms Persistent45.realizable_image
#print axioms Persistent45.realizable_option_const
#print axioms Persistent45.realizable_one
#print axioms Persistent45.realizable_two
#print axioms Persistent45.realizable_of_laminar
#print axioms Persistent45.laminar_of_zero_loss
#print axioms Persistent45.realizable_compl_singleton
#print axioms Persistent45.not_laminar_three
#print axioms Persistent45.full_support_forces
#print axioms Persistent45.empty_support_forces
