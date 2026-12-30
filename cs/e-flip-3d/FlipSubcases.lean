import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# e-flip-3d — non-progress subcases (entry 546)

Own explicit definitions.  Whether the flip graph of
tetrahedralisations of every finite set of points in `R^3` in
general position (2-to-3 bistellar flips, all points used) is
connected is untouched; no connectivity proof and no
disconnected example in general position is given here.
Catalogue known: connected in the plane; disconnected
examples in higher dimensions.

Proved, for abstract tetrahedralisations as finite sets of
4-element vertex sets and a flip replacing two tetrahedra by
three (or conversely) over a common remainder: a tetrahedron
has 4 faces and 6 edges; the number of tetrahedralisations
using vertices from an `n`-set is at most `n.choose 4`;
face incidences double-count to `4 * |T|`; the boundary /
interior face arithmetic `4T = 2I + B` together with Euler's
formula `V - E + F - T = 1` forces `B = 2E - 2V - 2T + 2`;
flips are symmetric and irreflexive, change the tetrahedron
count by exactly one (so flip parity of the count), preserve
total volume when the two sides of the bipyramid have equal
volume, and preserve the used vertex set when both sides use
the same vertices; flip reachability is an equivalence
relation, so components partition the tetrahedralisations.
-/

namespace FlipSubcases

open Finset

variable {α : Type*} [DecidableEq α]

/-- Faces of a tetrahedron: its 3-element subsets. -/
def faces (t : Finset α) : Finset (Finset α) := t.powersetCard 3

/-- Edges of a tetrahedron: its 2-element subsets. -/
def edges (t : Finset α) : Finset (Finset α) := t.powersetCard 2

omit [DecidableEq α] in
theorem card_faces_of_card_four {t : Finset α} (ht : t.card = 4) :
    (faces t).card = 4 := by
  simp [faces, Finset.card_powersetCard, ht]

omit [DecidableEq α] in
theorem card_edges_of_card_four {t : Finset α} (ht : t.card = 4) :
    (edges t).card = 6 := by
  rw [edges, Finset.card_powersetCard, ht]
  rfl

omit [DecidableEq α] in
/-- At most `n.choose 4` tetrahedra on `n` labelled vertices. -/
theorem card_le_choose_four {s : Finset α} {T : Finset (Finset α)}
    (hT : ∀ t ∈ T, t ⊆ s ∧ t.card = 4) :
    T.card ≤ Nat.choose s.card 4 := by
  have hsub : T ⊆ s.powersetCard 4 := by
    intro t ht
    simp only [Finset.mem_powersetCard]
    exact hT t ht
  calc T.card ≤ (s.powersetCard 4).card := Finset.card_le_card hsub
    _ = Nat.choose s.card 4 := Finset.card_powersetCard 4 s

/-- Face incidences double-count: summing face counts over
tetrahedra equals summing, over all faces that occur, the
number of tetrahedra containing the face. -/
theorem sum_faces_eq (T : Finset (Finset α)) :
    ∑ t ∈ T, (faces t).card
      = ∑ f ∈ T.biUnion faces, (T.filter (fun t => f ∈ faces t)).card := by
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => ⟨p.2, p.1⟩)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_filter] at hp ⊢
    exact ⟨⟨p.1, hp.1, hp.2⟩, hp.1, hp.2⟩
  · intro p _ q _ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨h2, h1⟩ := h
    cases p; cases q
    simp_all
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_filter] at hq
    exact ⟨⟨q.2, q.1⟩, by simp [hq.2.1, hq.2.2], by simp⟩

/-- If every tetrahedron has 4 faces, total incidences are `4|T|`. -/
theorem sum_faces_eq_four_mul {T : Finset (Finset α)}
    (hT : ∀ t ∈ T, t.card = 4) :
    ∑ f ∈ T.biUnion faces, (T.filter (fun t => f ∈ faces t)).card
      = 4 * T.card := by
  rw [← sum_faces_eq]
  rw [Finset.sum_congr rfl (fun t ht => card_faces_of_card_four (hT t ht))]
  simp [Finset.sum_const, mul_comm]

/-- Boundary/interior arithmetic: `4T = 2I + B`, `F = I + B` and
Euler `V - E + F - T = 1` force `B = 2E - 2V - 2T + 2`. -/
theorem boundary_of_euler {V E F T I B : ℤ}
    (hcount : 4 * T = 2 * I + B) (hF : F = I + B)
    (heuler : V - E + F - T = 1) :
    B = 2 * E - 2 * V - 2 * T + 2 := by linarith

/-- A 2-to-3 flip (or its reverse) over a common remainder. -/
def Flip (A B : Finset (Finset α)) : Prop :=
  ∃ C D E : Finset (Finset α),
    Disjoint C D ∧ Disjoint C E ∧ A = C ∪ D ∧ B = C ∪ E ∧
      ((D.card = 2 ∧ E.card = 3) ∨ (D.card = 3 ∧ E.card = 2))

theorem flip_symm {A B : Finset (Finset α)} (h : Flip A B) : Flip B A := by
  obtain ⟨C, D, E, hCD, hCE, rfl, rfl, hcard⟩ := h
  refine ⟨C, E, D, hCE, hCD, rfl, rfl, ?_⟩
  rcases hcard with ⟨hD, hE⟩ | ⟨hD, hE⟩
  · exact Or.inr ⟨hE, hD⟩
  · exact Or.inl ⟨hE, hD⟩

theorem card_flip {A B : Finset (Finset α)} (h : Flip A B) :
    B.card = A.card + 1 ∨ A.card = B.card + 1 := by
  obtain ⟨C, D, E, hCD, hCE, rfl, rfl, hcard⟩ := h
  rw [Finset.card_union_of_disjoint hCD, Finset.card_union_of_disjoint hCE]
  rcases hcard with ⟨hD, hE⟩ | ⟨hD, hE⟩ <;> omega

theorem not_flip_self (A : Finset (Finset α)) : ¬ Flip A A := by
  intro h
  rcases card_flip h with h1 | h1 <;> omega

/-- A flip changes the parity of the tetrahedron count. -/
theorem parity_flip {A B : Finset (Finset α)} (h : Flip A B) :
    A.card % 2 ≠ B.card % 2 := by
  rcases card_flip h with h1 | h1 <;> omega

/-- Volume is preserved when the two sides of the flipped
bipyramid have equal total volume. -/
theorem sum_flip {A B : Finset (Finset α)} (vol : Finset α → ℝ)
    (h : ∃ C D E : Finset (Finset α),
      Disjoint C D ∧ Disjoint C E ∧ A = C ∪ D ∧ B = C ∪ E ∧
        ∑ t ∈ D, vol t = ∑ t ∈ E, vol t) :
    ∑ t ∈ B, vol t = ∑ t ∈ A, vol t := by
  obtain ⟨C, D, E, hCD, hCE, rfl, rfl, hvol⟩ := h
  rw [Finset.sum_union hCD, Finset.sum_union hCE, hvol]

/-- The used vertex set is preserved when both sides of the
flip use the same vertices. -/
theorem biUnion_flip {A B : Finset (Finset α)}
    (h : ∃ C D E : Finset (Finset α),
      A = C ∪ D ∧ B = C ∪ E ∧ D.biUnion id = E.biUnion id) :
    B.biUnion id = A.biUnion id := by
  obtain ⟨C, D, E, rfl, rfl, hverts⟩ := h
  have hsplit : ∀ X Y : Finset (Finset α),
      (X ∪ Y).biUnion id = X.biUnion id ∪ Y.biUnion id := by
    intro X Y
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨t, ht | ht, hx⟩
      · exact Or.inl ⟨t, ht, hx⟩
      · exact Or.inr ⟨t, ht, hx⟩
    · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact ⟨t, Or.inl ht, hx⟩
      · exact ⟨t, Or.inr ht, hx⟩
  rw [hsplit, hsplit, hverts]

/-- Flip reachability: the connected-component relation. -/
def Reach (A B : Finset (Finset α)) : Prop :=
  Relation.ReflTransGen Flip A B

theorem reach_refl (A : Finset (Finset α)) : Reach A A :=
  Relation.ReflTransGen.refl

theorem reach_trans {A B C : Finset (Finset α)}
    (h₁ : Reach A B) (h₂ : Reach B C) : Reach A C :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reach_symm {A B : Finset (Finset α)} (h : Reach A B) : Reach B A := by
  induction h with
  | refl => exact reach_refl _
  | tail _ hstep ih => exact reach_trans (Relation.ReflTransGen.single (flip_symm hstep)) ih

/-- Reachability is an equivalence relation on tetrahedralisations,
so flip components partition them. -/
theorem reach_equivalence : Equivalence (Reach (α := α)) :=
  ⟨reach_refl, reach_symm, reach_trans⟩

theorem main_subcase {A B : Finset (Finset α)} (h : Flip A B) :
    Flip B A ∧ A.card % 2 ≠ B.card % 2 ∧ Reach A B :=
  ⟨flip_symm h, parity_flip h, Relation.ReflTransGen.single h⟩

#print axioms card_faces_of_card_four
#print axioms card_edges_of_card_four
#print axioms card_le_choose_four
#print axioms sum_faces_eq
#print axioms sum_faces_eq_four_mul
#print axioms boundary_of_euler
#print axioms flip_symm
#print axioms card_flip
#print axioms not_flip_self
#print axioms parity_flip
#print axioms sum_flip
#print axioms biUnion_flip
#print axioms reach_refl
#print axioms reach_trans
#print axioms reach_symm
#print axioms reach_equivalence
#print axioms main_subcase

end FlipSubcases
