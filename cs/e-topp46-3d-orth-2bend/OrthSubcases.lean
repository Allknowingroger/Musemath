import Mathlib.Tactic

/-!
# e-topp46-3d-orth-2bend — subcases (explicitly non-progress)

Stated problem: does every simple graph of maximum degree at most 6
have a 3D orthogonal grid point-drawing (vertices at grid points,
edges as axis-parallel polylines, internally disjoint) with at most
two bends per edge?  Known (from the statement): true for maximum
degree at most 5, and three bends always suffice.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target; the degree-6 two-bend
question is untouched.  What is formalised here is the local
geometry every such drawing must respect:

* any two grid points are joined by an axis-parallel route with at
  most two bends (three segments), so the bend budget is never the
  obstruction for a single edge — disjointness is;
* one bend (two segments) suffices exactly when the endpoints share
  a coordinate, and zero bends exactly when they share two;
* an axis-parallel first step from a vertex has only six possible
  directions, so internally disjoint routes force degree at most 6:
  the stated bound is the largest degree for which the question can
  even be asked.

Genuine attempt (double thinking time): heuristic placement and
greedy two-bend routing for `K₇`, `K₆,₆` and circulant 6-regular
graphs on 14 and 20 vertices never reached zero conflicts, and no
general construction or counterexample was found.  See the folder
README for the numbers.
-/

namespace Orth57

/-- A grid point in three dimensions. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- An axis-parallel segment: the endpoints share two coordinates. -/
def AxisSeg (p q : Pt) : Prop :=
  (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
    (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2)

/-- A route with at most two bends: three axis-parallel segments. -/
def Route2 (p q : Pt) : Prop :=
  ∃ a b : Pt, AxisSeg p a ∧ AxisSeg a b ∧ AxisSeg b q

/-- A route with at most one bend: two axis-parallel segments. -/
def Route1 (p q : Pt) : Prop :=
  ∃ a : Pt, AxisSeg p a ∧ AxisSeg a q

theorem axisSeg_refl (p : Pt) : AxisSeg p p := by
  left; exact ⟨rfl, rfl⟩

theorem axisSeg_symm {p q : Pt} (h : AxisSeg p q) : AxisSeg q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)

/-- Two bends always suffice for a single edge: change the
coordinates one at a time. -/
theorem route2_always (p q : Pt) : Route2 p q := by
  refine ⟨(q.1, p.2.1, p.2.2), (q.1, q.2.1, p.2.2), ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩

/-- One bend suffices exactly when the endpoints share a coordinate. -/
theorem route1_iff (p q : Pt) :
    Route1 p q ↔ p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2 := by
  constructor
  · rintro ⟨a, ha, hb⟩
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hb with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact Or.inl (h1.trans g1)
    · exact Or.inl (h1.trans g1)
    · exact Or.inr (Or.inl (h2.trans g1))
    · exact Or.inl (h1.trans g1)
    · exact Or.inl (h1.trans g1)
    · exact Or.inr (Or.inr (h2.trans g2))
    · exact Or.inr (Or.inl (h1.trans g2))
    · exact Or.inr (Or.inr (h2.trans g2))
    · exact Or.inr (Or.inl (h1.trans g1))
  · rintro (h | h | h)
    · exact ⟨(p.1, q.2.1, p.2.2), Or.inr (Or.inl ⟨rfl, rfl⟩),
        Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(q.1, p.2.1, p.2.2), Or.inr (Or.inr ⟨rfl, rfl⟩),
        Or.inl ⟨rfl, h⟩⟩
    · exact ⟨(q.1, p.2.1, p.2.2), Or.inr (Or.inr ⟨rfl, rfl⟩),
        Or.inr (Or.inl ⟨rfl, h⟩)⟩

/-- Zero bends exactly when the endpoints share two coordinates;
this is the definition, recorded for the hierarchy. -/
theorem route0_iff (p q : Pt) :
    AxisSeg p q ↔ (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨
      (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) :=
  Iff.rfl

theorem route1_of_axisSeg {p q : Pt} (h : AxisSeg p q) : Route1 p q :=
  ⟨p, axisSeg_refl p, h⟩

theorem route2_of_route1 {p q : Pt} (h : Route1 p q) : Route2 p q := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, q, ha, hb, axisSeg_refl q⟩

/-- The six axis directions. -/
def dirs : List Pt :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

theorem dirs_length : dirs.length = 6 := rfl

theorem dirs_nodup : dirs.Nodup := by decide

/-- A unit axis step: exactly one coordinate is `±1`, the rest `0`. -/
def IsUnitStep (v : Pt) : Prop :=
  (v.2.1 = 0 ∧ v.2.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1)) ∨
  (v.1 = 0 ∧ v.2.2 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = -1)) ∨
  (v.1 = 0 ∧ v.2.1 = 0 ∧ (v.2.2 = 1 ∨ v.2.2 = -1))

theorem isUnitStep_mem_dirs {v : Pt} (h : IsUnitStep v) : v ∈ dirs := by
  rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;>
    · obtain ⟨a, b, c⟩ := v
      simp only [] at *
      subst_vars
      decide

/-- Internally disjoint routes leaving a vertex must use distinct
first-step directions; there are six, so the degree is at most 6.
Stated abstractly: an injective assignment of incident edges to the
six directions bounds their number by 6. -/
theorem degree_le_six {ι : Type*} [Fintype ι] (f : ι → Fin 6)
    (hf : Function.Injective f) : Fintype.card ι ≤ 6 := by
  have := Fintype.card_le_of_injective f hf
  simpa using this

/-- A vertex of degree 6 in such a drawing uses every direction
exactly once. -/
theorem degree_six_uses_all {ι : Type*} [Fintype ι] (f : ι → Fin 6)
    (hf : Function.Injective f) (hcard : Fintype.card ι = 6) :
    Function.Surjective f := by
  have h := Fintype.bijective_iff_injective_and_card f
  exact (h.mpr ⟨hf, by rw [hcard]; simp⟩).2

theorem main_subcase :
    (∀ p q : Pt, Route2 p q) ∧
    (∀ p q : Pt, Route1 p q ↔
      p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) ∧
    dirs.length = 6 ∧ dirs.Nodup :=
  ⟨route2_always, route1_iff, dirs_length, dirs_nodup⟩

end Orth57

#print axioms Orth57.axisSeg_refl
#print axioms Orth57.axisSeg_symm
#print axioms Orth57.route2_always
#print axioms Orth57.route1_iff
#print axioms Orth57.route0_iff
#print axioms Orth57.route1_of_axisSeg
#print axioms Orth57.route2_of_route1
#print axioms Orth57.dirs_nodup
#print axioms Orth57.isUnitStep_mem_dirs
#print axioms Orth57.degree_le_six
#print axioms Orth57.degree_six_uses_all
#print axioms Orth57.main_subcase
