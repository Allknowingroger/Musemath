import Mathlib.Tactic

/-!
# e-topp64-polycube-unfold — subcases (explicitly non-progress)

Stated problem: is there a genus-zero polycube (cubes glued
face to face, surface a sphere) that cannot be unfolded into
one non-overlapping planar piece when cuts may follow any cube
edge on its surface?

This file uses its own explicit definitions.  It is **not**
claimed as a proof of the posed target: no general unfolding
construction and no non-unfoldable counterexample is proved
here, and genus / surface topology are not formalised.

Genuine attempt (side probes, not formalised): all free
polycubes with at most 7 cubes were enumerated; every
manifold (no pinched edge) example had an overlap-free
edge unfolding found by randomised spanning-tree growth
(at most 8 trials needed), as did every manifold random
genus-zero example tested with 10, 15, 20 and 30 cubes
(60 each, pinched examples excluded).  No counterexample
and no general construction was found.

Proved here: the surface-face count formula
`faces + directed internal adjacencies = 6 * cubes`, the
directed internal count is even, every nonempty polycube
has at least six surface faces (one in each direction) and
at most `6 * cubes`, single cube / domino face counts, an
injective net placement has exactly as many squares as
faces and cannot fit in a grid smaller than the face count,
and the Euler consequence `F = E - V + 2` for a sphere.
-/

namespace Polycube

abbrev Cell := ℤ × ℤ × ℤ

def dirs : List Cell :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

def dirSet : Finset Cell := dirs.toFinset

theorem card_dirSet : dirSet.card = 6 := by decide

/-- Surface faces: a cube together with an outward direction
whose neighbouring cell is absent. -/
def faces (S : Finset Cell) : Finset (Cell × Cell) :=
  (S ×ˢ dirSet).filter (fun p => p.1 + p.2 ∉ S)

/-- Directed internal adjacencies: a cube together with a
direction whose neighbouring cell is present. -/
def internal (S : Finset Cell) : Finset (Cell × Cell) :=
  (S ×ˢ dirSet).filter (fun p => p.1 + p.2 ∈ S)

theorem mem_faces {S : Finset Cell} {c d : Cell} :
    (c, d) ∈ faces S ↔ c ∈ S ∧ d ∈ dirSet ∧ c + d ∉ S := by
  simp [faces, and_assoc]

theorem card_faces_add_internal (S : Finset Cell) :
    (faces S).card + (internal S).card = 6 * S.card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := S ×ˢ dirSet) (fun p : Cell × Cell => p.1 + p.2 ∉ S)
  simp only [faces, internal, not_not] at h ⊢
  rw [h, Finset.card_product, card_dirSet, mul_comm]

theorem card_faces_le (S : Finset Cell) :
    (faces S).card ≤ 6 * S.card := by
  have h := card_faces_add_internal S
  omega

private lemma even_card_of_invol {α : Type*} [DecidableEq α]
    (g : α → α) : ∀ (n : ℕ) (s : Finset α), s.card = n →
    (∀ x ∈ s, g x ∈ s) → (∀ x ∈ s, g x ≠ x) →
    (∀ x ∈ s, g (g x) = x) → Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hmaps hne hinv
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      set t := (s.erase a).erase (g a) with ht
      have hga : g a ∈ s := hmaps a ha
      have hne' : g a ≠ a := hne a ha
      have htcard : t.card + 2 = s.card := by
        rw [ht, Finset.card_erase_of_mem (by
          simp [Finset.mem_erase, hne', hga]),
          Finset.card_erase_of_mem ha]
        have : 2 ≤ s.card := by
          rw [← Finset.card_pair hne']
          exact Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        omega
      have htmaps : ∀ x ∈ t, g x ∈ t := by
        intro x hx
        simp only [ht, Finset.mem_erase] at hx ⊢
        obtain ⟨hx1, hx2, hxs⟩ := hx
        refine ⟨?_, ?_, hmaps x hxs⟩
        · intro h
          apply hx2
          have := congrArg g h
          rwa [hinv x hxs, hinv a ha] at this
        · intro h
          apply hx1
          have := congrArg g h
          rwa [hinv x hxs] at this
      have hteven : Even t.card := ih t.card (by omega) t rfl htmaps
        (fun x hx => hne x (by
          simp only [ht, Finset.mem_erase] at hx; exact hx.2.2))
        (fun x hx => hinv x (by
          simp only [ht, Finset.mem_erase] at hx; exact hx.2.2))
      obtain ⟨k, hk⟩ := hteven
      exact ⟨k + 1, by omega⟩

/-- The directed internal adjacency count is even: reversing
each directed adjacency is a fixed-point-free involution. -/
theorem even_card_internal (S : Finset Cell) :
    Even (internal S).card := by
  apply even_card_of_invol (fun p : Cell × Cell => (p.1 + p.2, -p.2))
    (internal S).card (internal S) rfl
  · intro p hp
    simp only [internal, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨hc, hd⟩, hmem⟩ := hp
    refine ⟨⟨hmem, ?_⟩, ?_⟩
    · simp [dirSet, dirs] at hd ⊢
      rcases hd with h | h | h | h | h | h <;> simp [h]
    · have : p.1 + p.2 + -p.2 = p.1 := by abel
      rw [this]; exact hc
  · intro p hp heq
    simp only [internal, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hc, hd⟩, hmem⟩ := hp
    have h2 : -p.2 = p.2 := congrArg Prod.snd heq
    simp [dirSet, dirs] at hd
    rcases hd with h | h | h | h | h | h <;> rw [h] at h2 <;> simp at h2
  · intro p hp
    ext <;> simp

/-- Every direction occurs as the outward normal of some
surface face of a nonempty polycube. -/
theorem exists_face_of_dir {S : Finset Cell} (hS : S.Nonempty)
    {d : Cell} (hd : d ∈ dirSet) :
    ∃ c, (c, d) ∈ faces S := by
  classical
  set f : Cell → ℤ := fun c => c.1 * d.1 + c.2.1 * d.2.1 + c.2.2 * d.2.2 with hf
  obtain ⟨c, hcS, hcmax⟩ := S.exists_max_image f hS
  refine ⟨c, mem_faces.mpr ⟨hcS, hd, ?_⟩⟩
  intro hmem
  have hle := hcmax (c + d) hmem
  have hstep : f (c + d) = f c + 1 := by
    simp [dirSet, dirs] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hf] <;> ring
  omega

theorem six_le_card_faces {S : Finset Cell} (hS : S.Nonempty) :
    6 ≤ (faces S).card := by
  classical
  set g : Cell → Cell := fun d =>
    if hd : d ∈ dirSet then Classical.choose (exists_face_of_dir hS hd)
    else 0 with hgdef
  have hg : ∀ d ∈ dirSet, (g d, d) ∈ faces S := by
    intro d hd
    simp only [hgdef, dif_pos hd]
    exact Classical.choose_spec (exists_face_of_dir hS hd)
  have hinj : Set.InjOn (fun d => (g d, d)) dirSet := by
    intro a _ b _ hab
    exact congrArg Prod.snd hab
  have hle := Finset.card_le_card_of_injOn (fun d => (g d, d)) hg hinj
  rwa [card_dirSet] at hle

theorem card_faces_singleton :
    (faces {(0, 0, 0)}).card = 6 := by decide

theorem card_faces_domino :
    (faces {(0, 0, 0), (1, 0, 0)}).card = 10 := by decide

/-- A net placement: surface faces placed on planar squares. -/
def IsNet (S : Finset Cell) (place : Cell × Cell → ℤ × ℤ) : Prop :=
  Set.InjOn place (faces S)

theorem card_image_of_isNet {S : Finset Cell}
    {place : Cell × Cell → ℤ × ℤ} (h : IsNet S place) :
    ((faces S).image place).card = (faces S).card :=
  Finset.card_image_of_injOn h

/-- A net cannot fit into a grid with fewer squares than
there are surface faces. -/
theorem card_faces_le_of_isNet_into {S : Finset Cell}
    {place : Cell × Cell → ℤ × ℤ} (h : IsNet S place)
    {G : Finset (ℤ × ℤ)} (hG : ∀ p ∈ faces S, place p ∈ G) :
    (faces S).card ≤ G.card := by
  rw [← card_image_of_isNet h]
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact hG p hp

/-- Euler consequence for a spherical surface: the number
of faces is determined by vertices and edges. -/
theorem faces_eq_of_euler {V E F : ℕ} (h : V + F = E + 2) :
    F = E + 2 - V := by omega

theorem main_subcase {S : Finset Cell} (hS : S.Nonempty) :
    6 ≤ (faces S).card ∧ (faces S).card ≤ 6 * S.card ∧
    (faces S).card + (internal S).card = 6 * S.card ∧
    Even (internal S).card :=
  ⟨six_le_card_faces hS, card_faces_le S,
   card_faces_add_internal S, even_card_internal S⟩

#print axioms card_faces_add_internal
#print axioms even_card_internal
#print axioms exists_face_of_dir
#print axioms six_le_card_faces
#print axioms card_faces_singleton
#print axioms card_image_of_isNet
#print axioms card_faces_le_of_isNet_into
#print axioms main_subcase

end Polycube
