import Mathlib.Tactic

/-!
# Two connected polyominoes, translations only — subcases

Own explicit definitions.  Explicitly non-progress: whether tiling
the plane by translates of two given connected polyominoes is
decidable is untouched.  We prove basic facts about translates of a
finite tile (cardinality, disjointness criterion, connectedness
preserved), counting and colouring invariants for tilings of a
finite region by translates of two tiles, decidability of every
bounded (finite-anchor) tiling question, and that a single cell
tiles every finite region.
-/

namespace Polyomino

/-- A cell of the square lattice. -/
abbrev Cell := ℤ × ℤ

/-- A tile: a finite set of cells. -/
abbrev Tile := Finset Cell

/-- Translate a tile by `t`. -/
def translate (t : Cell) (A : Tile) : Tile :=
  A.image (· + t)

theorem mem_translate {t : Cell} {A : Tile} {z : Cell} :
    z ∈ translate t A ↔ ∃ a ∈ A, a + t = z := by
  simp only [translate, Finset.mem_image]

theorem card_translate (t : Cell) (A : Tile) :
    (translate t A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact add_right_cancel h

theorem translate_zero (A : Tile) : translate 0 A = A := by
  simp [translate]

theorem translate_add (s t : Cell) (A : Tile) :
    translate (s + t) A = translate t (translate s A) := by
  ext z
  simp only [mem_translate]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + s, ⟨a, ha, rfl⟩, by abel⟩
  · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by abel⟩

/-- Two translates of the same tile are disjoint iff the difference
of the anchors is not a difference of two cells of the tile. -/
theorem disjoint_translate_iff {A : Tile} {s t : Cell} :
    Disjoint (translate s A) (translate t A) ↔
      ∀ a ∈ A, ∀ b ∈ A, a + s ≠ b + t := by
  rw [Finset.disjoint_left]
  constructor
  · intro h a ha b hb hab
    exact h (by rw [mem_translate]; exact ⟨a, ha, rfl⟩)
      (by rw [mem_translate]; exact ⟨b, hb, hab.symm⟩)
  · intro h z hz1 hz2
    rw [mem_translate] at hz1 hz2
    obtain ⟨a, ha, rfl⟩ := hz1
    obtain ⟨b, hb, hba⟩ := hz2
    exact h a ha b hb hba.symm

/-- Edge-adjacency of cells. -/
def Adj (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) ∨
  (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1))

theorem adj_add (t : Cell) {x y : Cell} (h : Adj x y) :
    Adj (x + t) (y + t) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor
    · simp at h1 ⊢; omega
    · rcases h2 with h2 | h2 <;> simp <;> omega
  · right
    constructor
    · simp at h1 ⊢; omega
    · rcases h2 with h2 | h2 <;> simp <;> omega

/-- A tile is connected if any two of its cells are joined by an
adjacency path staying inside the tile. -/
def Connected (A : Tile) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A,
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ Adj u v) x y

theorem connected_translate {A : Tile} (hA : Connected A) (t : Cell) :
    Connected (translate t A) := by
  intro x hx y hy
  rw [mem_translate] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have key : ∀ {u v : Cell},
      Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ Adj u v) u v →
      Relation.ReflTransGen
        (fun u v => u ∈ translate t A ∧ v ∈ translate t A ∧ Adj u v)
        (u + t) (v + t) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        rename_i u v _
        exact ih.tail ⟨by rw [mem_translate]; exact ⟨u, hstep.1, rfl⟩,
          by rw [mem_translate]; exact ⟨v, hstep.2.1, rfl⟩,
          adj_add t hstep.2.2⟩
  exact key (hA a ha b hb)

/-- A tiling of a finite region `R` by translates of tiles `A` and
`B`: finite anchor sets whose translates are pairwise disjoint and
cover `R`. -/
structure Tiling (A B R : Tile) where
  anchorsA : Finset Cell
  anchorsB : Finset Cell
  pairwise_disjoint :
    ∀ p ∈ anchorsA ×ˢ anchorsB,
      Disjoint (translate p.1 A) (translate p.2 B)
  disjointA :
    ∀ s ∈ anchorsA, ∀ t ∈ anchorsA, s ≠ t →
      Disjoint (translate s A) (translate t A)
  disjointB :
    ∀ s ∈ anchorsB, ∀ t ∈ anchorsB, s ≠ t →
      Disjoint (translate s B) (translate t B)
  covers :
    (anchorsA.biUnion fun s => translate s A) ∪
      (anchorsB.biUnion fun s => translate s B) = R

theorem card_biUnion_translate {A : Tile} {S : Finset Cell}
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      Disjoint (translate s A) (translate t A)) :
    (S.biUnion fun s => translate s A).card = S.card * A.card := by
  rw [Finset.card_biUnion]
  · simp [card_translate, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro s hs t ht hst
    exact hdisj s hs t ht hst

/-- Counting invariant: in any tiling of `R` by `a` translates of
`A` and `b` translates of `B`, `a * |A| + b * |B| = |R|`. -/
theorem tiling_count {A B R : Tile} (T : Tiling A B R) :
    T.anchorsA.card * A.card + T.anchorsB.card * B.card = R.card := by
  have hdisj : Disjoint (T.anchorsA.biUnion fun s => translate s A)
      (T.anchorsB.biUnion fun s => translate s B) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_biUnion] at hz1 hz2
    obtain ⟨s, hs, hzs⟩ := hz1
    obtain ⟨t, ht, hzt⟩ := hz2
    exact Finset.disjoint_left.mp
      (T.pairwise_disjoint (s, t) (Finset.mk_mem_product hs ht)) hzs hzt
  have := congrArg Finset.card T.covers
  rw [Finset.card_union_of_disjoint hdisj,
    card_biUnion_translate T.disjointA,
    card_biUnion_translate T.disjointB] at this
  exact this

/-- Colouring invariant: if every translate of `A` has `f`-weight
`cA` and every translate of `B` has `f`-weight `cB`, then the total
`f`-weight of a tiled region is `a * cA + b * cB`. -/
theorem tiling_weight {A B R : Tile} (T : Tiling A B R)
    (f : Cell → ℤ) (cA cB : ℤ)
    (hA : ∀ s, ∑ z ∈ translate s A, f z = cA)
    (hB : ∀ s, ∑ z ∈ translate s B, f z = cB) :
    ∑ z ∈ R, f z = T.anchorsA.card * cA + T.anchorsB.card * cB := by
  have hdisj : Disjoint (T.anchorsA.biUnion fun s => translate s A)
      (T.anchorsB.biUnion fun s => translate s B) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_biUnion] at hz1 hz2
    obtain ⟨s, hs, hzs⟩ := hz1
    obtain ⟨t, ht, hzt⟩ := hz2
    exact Finset.disjoint_left.mp
      (T.pairwise_disjoint (s, t) (Finset.mk_mem_product hs ht)) hzs hzt
  have hsum : ∑ z ∈ R, f z =
      ∑ z ∈ (T.anchorsA.biUnion fun s => translate s A) ∪
        (T.anchorsB.biUnion fun s => translate s B), f z := by
    rw [T.covers]
  rw [hsum, Finset.sum_union hdisj,
    Finset.sum_biUnion (fun s hs t ht hst => T.disjointA s hs t ht hst),
    Finset.sum_biUnion (fun s hs t ht hst => T.disjointB s hs t ht hst)]
  simp [hA, hB, Finset.sum_const]

/-- Every bounded tiling question is decidable: with anchors
restricted to a finite set, existence of a tiling is a finite
search.  (The unbounded plane question is the open one.) -/
instance decidable_bounded_tiling (A B R : Tile) (S : Finset Cell) :
    Decidable (∃ SA ⊆ S, ∃ SB ⊆ S,
      (∀ s ∈ SA, ∀ t ∈ SA, s ≠ t →
        Disjoint (translate s A) (translate t A)) ∧
      (∀ s ∈ SB, ∀ t ∈ SB, s ≠ t →
        Disjoint (translate s B) (translate t B)) ∧
      (∀ s ∈ SA, ∀ t ∈ SB,
        Disjoint (translate s A) (translate t B)) ∧
      (SA.biUnion fun s => translate s A) ∪
        (SB.biUnion fun s => translate s B) = R) := by
  infer_instance

/-- A single cell tiles every finite region (using only tile `A`). -/
theorem exists_tiling_singleton (R : Tile) :
    Nonempty (Tiling {0} {0} R) := by
  refine ⟨⟨R, ∅, ?_, ?_, ?_, ?_⟩⟩
  · simp
  · intro s hs t ht hst
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_translate] at hz1 hz2
    obtain ⟨a, ha, rfl⟩ := hz1
    obtain ⟨b, hb, hba⟩ := hz2
    simp at ha hb
    subst ha; subst hb
    simp at hba
    exact hst hba.symm
  · simp
  · simp [translate]

/-- Area obstruction: a region whose cardinality is not of the form
`a * |A| + b * |B|` admits no tiling by translates of `A` and `B`. -/
theorem no_tiling_of_card {A B R : Tile}
    (h : ∀ a b : ℕ, a * A.card + b * B.card ≠ R.card) :
    IsEmpty (Tiling A B R) :=
  ⟨fun T => h _ _ (tiling_count T)⟩

theorem main_subcase :
    (∀ (t : Cell) (A : Tile), (translate t A).card = A.card) ∧
    (∀ {A : Tile}, Connected A → ∀ t : Cell,
      Connected (translate t A)) ∧
    (∀ {A B R : Tile} (T : Tiling A B R),
      T.anchorsA.card * A.card + T.anchorsB.card * B.card = R.card) ∧
    (∀ R : Tile, Nonempty (Tiling {0} {0} R)) :=
  ⟨card_translate, fun hA t => connected_translate hA t,
    fun T => tiling_count T, exists_tiling_singleton⟩

#print axioms card_translate
#print axioms disjoint_translate_iff
#print axioms connected_translate
#print axioms tiling_count
#print axioms tiling_weight
#print axioms exists_tiling_singleton
#print axioms no_tiling_of_card
#print axioms main_subcase

end Polyomino
