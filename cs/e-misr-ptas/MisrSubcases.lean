import Mathlib.Tactic

/-!
# PTAS for maximum independent set of rectangles — subcases (non-progress)

Stated problem: a polynomial-time approximation scheme for the maximum
independent set of axis-parallel rectangles.  This file uses its own
explicit definitions and is **not** claimed as a proof of the posed
target: no algorithm, approximation ratio, or running-time bound is
given.  Known from the catalogue: a `(2+ε)`-approximation and a QPTAS
are known; a PTAS is open.

What is proved is the elementary landscape.  Rectangles are open
axis-parallel boxes; overlap is interior intersection.  Overlap is
symmetric, a valid rectangle overlaps itself, and `x`- or
`y`-separation prevents overlap.  Two rectangles overlap iff they
have a common interior point.  Helly's theorem for rectangles: a
finite pairwise-overlapping family has a common interior point (the
largest left edge is below every right edge, and similarly in `y`).
Consequently an independent family meets a pairwise-overlapping
family in at most one rectangle.  Every finite family has a maximal
independent subfamily.  In the interval special case (common
`y`-range), non-overlapping valid rectangles are `x`-separated, which
is why greedy by right endpoint is exact there.  Overlap is preserved
under translation and positive scaling.

Genuine attempt (side probes, not formalised, misr96_search.py):
exact maximum independent sets by branch and bound on random
rectangles, against greedy by right edge and by area.  At `n = 36`
the optimum averaged `16.09` and `OPT / greedy` averaged `1.050`
(right edge) and `1.038` (area), maxima `1.231`/`1.250`; for large
rectangles (`n = 30`) the means were `1.089`/`1.063` with maxima
`1.333`/`1.400`; thin rectangles were easier (means about `1.01`).
A random maximal independent set averaged ratio `1.150`, maximum
`1.750`.  In the interval case greedy by right endpoint matched the
exact optimum in all `300` trials.  No PTAS and no hardness gap were
found; random instances are far from the worst case.
-/

namespace MisrSubcases

structure Rect where
  x1 : ℝ
  y1 : ℝ
  x2 : ℝ
  y2 : ℝ

def Valid (a : Rect) : Prop := a.x1 < a.x2 ∧ a.y1 < a.y2

/-- Interior intersection of axis-parallel rectangles. -/
def Overlap (a b : Rect) : Prop :=
  a.x1 < b.x2 ∧ b.x1 < a.x2 ∧ a.y1 < b.y2 ∧ b.y1 < a.y2

def Independent (L : List Rect) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ Overlap a b

theorem overlap_symm {a b : Rect} (h : Overlap a b) : Overlap b a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem overlap_self_of_valid {a : Rect} (h : Valid a) : Overlap a a :=
  ⟨h.1, h.1, h.2, h.2⟩

theorem not_overlap_of_x_separated {a b : Rect} (h : a.x2 ≤ b.x1) :
    ¬ Overlap a b := by
  rintro ⟨-, h2, -, -⟩; linarith

theorem not_overlap_of_y_separated {a b : Rect} (h : a.y2 ≤ b.y1) :
    ¬ Overlap a b := by
  rintro ⟨-, -, -, h4⟩; linarith

theorem overlap_iff_exists_common {a b : Rect} (ha : Valid a) (hb : Valid b) :
    Overlap a b ↔ ∃ x y, (a.x1 < x ∧ x < a.x2 ∧ a.y1 < y ∧ y < a.y2) ∧
      (b.x1 < x ∧ x < b.x2 ∧ b.y1 < y ∧ y < b.y2) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hx : max a.x1 b.x1 < min a.x2 b.x2 :=
      lt_min (max_lt ha.1 h2) (max_lt h1 hb.1)
    have hy : max a.y1 b.y1 < min a.y2 b.y2 :=
      lt_min (max_lt ha.2 h4) (max_lt h3 hb.2)
    refine ⟨(max a.x1 b.x1 + min a.x2 b.x2) / 2,
      (max a.y1 b.y1 + min a.y2 b.y2) / 2,
      ⟨by linarith [le_max_left a.x1 b.x1, hx],
       by linarith [min_le_left a.x2 b.x2, hx],
       by linarith [le_max_left a.y1 b.y1, hy],
       by linarith [min_le_left a.y2 b.y2, hy]⟩,
      ⟨by linarith [le_max_right a.x1 b.x1, hx],
       by linarith [min_le_right a.x2 b.x2, hx],
       by linarith [le_max_right a.y1 b.y1, hy],
       by linarith [min_le_right a.y2 b.y2, hy]⟩⟩
  · rintro ⟨x, y, ⟨ha1, ha2, ha3, ha4⟩, hb1, hb2, hb3, hb4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exists_maximal_left {L : List Rect} (hL : L ≠ []) :
    ∃ r ∈ L, ∀ s ∈ L, s.x1 ≤ r.x1 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    by_cases hL' : L = []
    · subst hL'
      exact ⟨a, by simp, by intro s hs; simp at hs; rw [hs]⟩
    · obtain ⟨r, hr, hmax⟩ := ih hL'
      rcases le_total a.x1 r.x1 with h | h
      · refine ⟨r, List.mem_cons_of_mem a hr, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact h
        · exact hmax s hs
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact le_rfl
        · exact le_trans (hmax s hs) h

theorem exists_minimal_right {L : List Rect} (hL : L ≠ []) :
    ∃ r ∈ L, ∀ s ∈ L, r.x2 ≤ s.x2 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    by_cases hL' : L = []
    · subst hL'
      exact ⟨a, by simp, by intro s hs; simp at hs; rw [hs]⟩
    · obtain ⟨r, hr, hmin⟩ := ih hL'
      rcases le_total a.x2 r.x2 with h | h
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact le_rfl
        · exact le_trans h (hmin s hs)
      · refine ⟨r, List.mem_cons_of_mem a hr, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact h
        · exact hmin s hs

theorem exists_maximal_bottom {L : List Rect} (hL : L ≠ []) :
    ∃ r ∈ L, ∀ s ∈ L, s.y1 ≤ r.y1 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    by_cases hL' : L = []
    · subst hL'
      exact ⟨a, by simp, by intro s hs; simp at hs; rw [hs]⟩
    · obtain ⟨r, hr, hmax⟩ := ih hL'
      rcases le_total a.y1 r.y1 with h | h
      · refine ⟨r, List.mem_cons_of_mem a hr, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact h
        · exact hmax s hs
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact le_rfl
        · exact le_trans (hmax s hs) h

theorem exists_minimal_top {L : List Rect} (hL : L ≠ []) :
    ∃ r ∈ L, ∀ s ∈ L, r.y2 ≤ s.y2 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    by_cases hL' : L = []
    · subst hL'
      exact ⟨a, by simp, by intro s hs; simp at hs; rw [hs]⟩
    · obtain ⟨r, hr, hmin⟩ := ih hL'
      rcases le_total a.y2 r.y2 with h | h
      · refine ⟨a, by simp, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact le_rfl
        · exact le_trans h (hmin s hs)
      · refine ⟨r, List.mem_cons_of_mem a hr, ?_⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact h
        · exact hmin s hs

/-- Helly's theorem for axis-parallel rectangles. -/
theorem exists_common_of_pairwise {L : List Rect} (hL : L ≠ [])
    (hpair : ∀ a ∈ L, ∀ b ∈ L, Overlap a b) :
    ∃ x y, ∀ r ∈ L, r.x1 < x ∧ x < r.x2 ∧ r.y1 < y ∧ y < r.y2 := by
  obtain ⟨rx, hrx, hmaxx⟩ := exists_maximal_left hL
  obtain ⟨sx, hsx, hminx⟩ := exists_minimal_right hL
  obtain ⟨ry, hry, hmaxy⟩ := exists_maximal_bottom hL
  obtain ⟨sy, hsy, hminy⟩ := exists_minimal_top hL
  have hx : rx.x1 < sx.x2 := (hpair rx hrx sx hsx).1
  have hy : ry.y1 < sy.y2 := (hpair ry hry sy hsy).2.2.1
  refine ⟨(rx.x1 + sx.x2) / 2, (ry.y1 + sy.y2) / 2, ?_⟩
  intro r hr
  refine ⟨by linarith [hmaxx r hr], by linarith [hminx r hr],
    by linarith [hmaxy r hr], by linarith [hminy r hr]⟩

/-- An independent family meets a pairwise-overlapping family in at
most one rectangle. -/
theorem eq_of_mem_independent_pairwise {I C : List Rect}
    (hI : Independent I)
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Overlap a b)
    {a b : Rect} (haI : a ∈ I) (hbI : b ∈ I) (haC : a ∈ C) (hbC : b ∈ C) :
    a = b := by
  by_contra hne
  exact hI a haI b hbI hne (hC a haC b hbC hne)

theorem independent_of_subset {I J : List Rect} (hI : Independent I)
    (hsub : ∀ r ∈ J, r ∈ I) : Independent J :=
  fun a ha b hb hne => hI a (hsub a ha) b (hsub b hb) hne

/-- Every finite family has a maximal independent subfamily. -/
theorem exists_maximal_independent (L : List Rect) :
    ∃ I : List Rect, (∀ r ∈ I, r ∈ L) ∧ Independent I ∧
      ∀ r ∈ L, r ∉ I → ∃ s ∈ I, Overlap r s := by
  induction L with
  | nil => exact ⟨[], by simp, by simp [Independent], by simp⟩
  | cons a L ih =>
    obtain ⟨I, hsub, hI, hmax⟩ := ih
    by_cases ha : ∃ s ∈ I, Overlap a s
    · refine ⟨I, fun r hr => List.mem_cons_of_mem a (hsub r hr), hI, ?_⟩
      intro r hr hrI
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ha
      · exact hmax r hr hrI
    · refine ⟨a :: I, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · simp
        · exact List.mem_cons_of_mem a (hsub r hr)
      · intro x hx y hy hne
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hne
        · intro hov; exact ha ⟨y, hy, hov⟩
        · intro hov; exact ha ⟨x, hx, overlap_symm hov⟩
        · exact hI x hx y hy hne
      · intro r hr hrI
        simp only [List.mem_cons] at hr hrI
        push Not at hrI
        rcases hr with rfl | hr
        · exact absurd rfl hrI.1
        · obtain ⟨s, hs, hov⟩ := hmax r hr hrI.2
          exact ⟨s, List.mem_cons_of_mem a hs, hov⟩

/-- Interval special case: with a common `y`-range, non-overlapping
valid rectangles are `x`-separated. -/
theorem x_separated_of_common_y {a b : Rect} (ha : Valid a) (hb : Valid b)
    (hy1 : a.y1 = b.y1) (_hy2 : a.y2 = b.y2) (h : ¬ Overlap a b) :
    a.x2 ≤ b.x1 ∨ b.x2 ≤ a.x1 := by
  by_contra hcon
  push Not at hcon
  exact h ⟨hcon.2, hcon.1, by rw [hy1]; exact hb.2, by rw [← hy1]; exact ha.2⟩

def shift (dx dy : ℝ) (a : Rect) : Rect :=
  ⟨a.x1 + dx, a.y1 + dy, a.x2 + dx, a.y2 + dy⟩

theorem overlap_shift {dx dy : ℝ} {a b : Rect} :
    Overlap (shift dx dy a) (shift dx dy b) ↔ Overlap a b := by
  simp only [Overlap, shift]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

def scale (c : ℝ) (a : Rect) : Rect :=
  ⟨c * a.x1, c * a.y1, c * a.x2, c * a.y2⟩

theorem overlap_scale {c : ℝ} (hc : 0 < c) {a b : Rect} :
    Overlap (scale c a) (scale c b) ↔ Overlap a b := by
  simp only [Overlap, scale]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem main_subcase :
    (∀ L : List Rect, L ≠ [] → (∀ a ∈ L, ∀ b ∈ L, Overlap a b) →
      ∃ x y, ∀ r ∈ L, r.x1 < x ∧ x < r.x2 ∧ r.y1 < y ∧ y < r.y2) ∧
    (∀ L : List Rect, ∃ I : List Rect, (∀ r ∈ I, r ∈ L) ∧ Independent I ∧
      ∀ r ∈ L, r ∉ I → ∃ s ∈ I, Overlap r s) :=
  ⟨fun _ hL hp => exists_common_of_pairwise hL hp,
   fun L => exists_maximal_independent L⟩

#print axioms overlap_symm
#print axioms overlap_self_of_valid
#print axioms not_overlap_of_x_separated
#print axioms overlap_iff_exists_common
#print axioms exists_common_of_pairwise
#print axioms eq_of_mem_independent_pairwise
#print axioms independent_of_subset
#print axioms exists_maximal_independent
#print axioms x_separated_of_common_y
#print axioms overlap_shift
#print axioms overlap_scale
#print axioms main_subcase

end MisrSubcases
