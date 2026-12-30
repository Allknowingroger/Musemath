import Mathlib.Tactic

/-!
Non-progress subcases for
`dirichlet-stereohedron-more-than-38-facets`
(Left to Solve chemistry iteration 29, entry 619; general
catalogue).

Posed target (catalogue title): can the Voronoi cell of a
crystal orbit have more than 38 faces?  No exact statement was
extracted (desk outage; chosen from stored catalogue ID/title
metadata, `known` fields not printed).  Own explicit
definitions below: a Voronoi half-space for a neighbour `p`,
its bisector plane, and abstract Euler/counting shadows for a
convex polyhedron.  This does **not** claim the posed problem,
which is untouched: no stereohedron with 39 or more faces is
constructed or ruled out.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace StereohedronSubcases

/-- A point of three-dimensional space. -/
abbrev Vec := ℝ × ℝ × ℝ

/-- Dot product. -/
def dot (u v : Vec) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Squared length. -/
def normSq (v : Vec) : ℝ := dot v v

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  simp [dot]; ring

theorem dot_add_left (u v w : Vec) :
    dot (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2) w =
      dot u w + dot v w := by
  simp [dot]; ring

theorem normSq_nonneg (v : Vec) : 0 ≤ normSq v := by
  unfold normSq dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _)

theorem normSq_eq_zero {v : Vec} (h : normSq v = 0) :
    v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
  have h1 : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 0 := by
    have h' : v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 = 0 := h
    calc v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
        = v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 := by ring
      _ = 0 := h'
  have := add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _) |>.mp h1
  obtain ⟨h2, h3⟩ := this
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h2
  exact ⟨sq_eq_zero_iff.mp h4, sq_eq_zero_iff.mp h5, sq_eq_zero_iff.mp h3⟩

/-- Points at least as close to the origin as to neighbour `p`,
written with squared distances expanded. -/
def halfSpace (p : Vec) : Set Vec :=
  {x | 2 * dot x p ≤ normSq p}

theorem origin_mem_halfSpace (p : Vec) : (0, 0, 0) ∈ halfSpace p := by
  simp [halfSpace, dot, normSq_nonneg]

/-- The midpoint of the neighbour segment lies on the bisector. -/
theorem midpoint_on_bisector (p : Vec) :
    2 * dot (p.1 / 2, p.2.1 / 2, p.2.2 / 2) p = normSq p := by
  simp [dot, normSq]; ring

theorem midpoint_mem_halfSpace (p : Vec) :
    (p.1 / 2, p.2.1 / 2, p.2.2 / 2) ∈ halfSpace p := by
  rw [halfSpace]
  exact le_of_eq (midpoint_on_bisector p)

/-- The neighbour itself is outside its own half-space unless
it is the origin: the bisector separates origin from `p`. -/
theorem neighbour_not_mem {p : Vec} (hp : normSq p ≠ 0) :
    p ∉ halfSpace p := by
  intro h
  have hpos : 0 < normSq p := lt_of_le_of_ne (normSq_nonneg p) (Ne.symm hp)
  have h' : 2 * dot p p ≤ normSq p := h
  have : dot p p = normSq p := rfl
  linarith

/-- Half-spaces are convex along segments (coordinatewise
convex combination shadow). -/
theorem halfSpace_segment {p x y : Vec} {t : ℝ}
    (hx : x ∈ halfSpace p) (hy : y ∈ halfSpace p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * dot ((1 - t) * x.1 + t * y.1,
      (1 - t) * x.2.1 + t * y.2.1,
      (1 - t) * x.2.2 + t * y.2.2) p ≤ normSq p := by
  have hdot : dot ((1 - t) * x.1 + t * y.1,
      (1 - t) * x.2.1 + t * y.2.1,
      (1 - t) * x.2.2 + t * y.2.2) p =
      (1 - t) * dot x p + t * dot y p := by
    simp [dot]; ring
  rw [hdot]
  have hx' : 2 * dot x p ≤ normSq p := hx
  have hy' : 2 * dot y p ≤ normSq p := hy
  nlinarith [hx', hy', ht0, ht1, normSq_nonneg p]

/-- Scaling a neighbour scales its bisector distance: the
midpoint squared length is a quarter of the neighbour's. -/
theorem midpoint_normSq (p : Vec) :
    normSq (p.1 / 2, p.2.1 / 2, p.2.2 / 2) = normSq p / 4 := by
  simp [normSq, dot]; ring

/-- Equal-length neighbours at squared distance at least the
common squared length have dot product at most half that
length: their directions are at least sixty degrees apart.
This is the angular-separation shadow for nearest neighbours. -/
theorem separation_dot_le_half {p q : Vec} {r : ℝ}
    (hp : normSq p = r) (hq : normSq q = r)
    (hdist : r ≤ normSq (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)) :
    dot p q ≤ r / 2 := by
  have hexp : normSq (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) =
      normSq p + normSq q - 2 * dot p q := by
    simp [normSq, dot]; ring
  rw [hexp, hp, hq] at hdist
  linarith

/-- Euler formula shadow: vertices from faces and edges. -/
theorem euler_vertices {V E F : ℤ} (h : V - E + F = 2) :
    V = 2 + E - F := by linarith

/-- Each facet has at least three edges and each edge lies in
two facets, so `3F ≤ 2E` (hypotheses are the counting inputs). -/
theorem facet_edge_bound {F E S : ℤ}
    (hfacet : 3 * F ≤ S) (hedge : S = 2 * E) : 3 * F ≤ 2 * E := by
  linarith

/-- Each vertex has degree at least three and degrees sum to
`2E`, so `3V ≤ 2E`. -/
theorem vertex_edge_bound {V E D : ℤ}
    (hvert : 3 * V ≤ D) (hdeg : D = 2 * E) : 3 * V ≤ 2 * E := by
  linarith

/-- The integer facet bound with `F = 39` forces `E ≥ 59`
(a weak bound; simplicity would force far more, below). -/
theorem edges_for_39_faces {E : ℤ} (h : 3 * 39 ≤ 2 * E) : 59 ≤ E := by
  omega

/-- A simple polyhedron (every vertex degree exactly three)
has `V = 2F - 4`. -/
theorem simple_vertices {V E F : ℤ}
    (heuler : V - E + F = 2) (hsimple : 3 * V = 2 * E) :
    V = 2 * F - 4 := by linarith

/-- A simple polyhedron has `E = 3F - 6`. -/
theorem simple_edges {V E F : ℤ}
    (heuler : V - E + F = 2) (hsimple : 3 * V = 2 * E) :
    E = 3 * F - 6 := by linarith

/-- The 38-face simple case: 72 vertices, 108 edges. -/
theorem simple_38 : (2 * 38 - 4 : ℤ) = 72 ∧ (3 * 38 - 6 : ℤ) = 108 := by
  norm_num

/-- The 39-face simple case: 74 vertices, 111 edges. -/
theorem simple_39 : (2 * 39 - 4 : ℤ) = 74 ∧ (3 * 39 - 6 : ℤ) = 111 := by
  norm_num

/-- In a simple polyhedron the facet side counts sum to
`6F - 12`, strictly below `6F`: some facet has at most five
sides (abstract form: the sum cannot have every term ≥ 6). -/
theorem facet_side_sum_lt {F S : ℤ} (hS : S = 6 * F - 12) :
    S < 6 * F := by linarith

theorem not_all_facets_hexagonal {F S : ℤ}
    (hS : S = 6 * F - 12) (hall : 6 * F ≤ S) : False := by linarith

/-- Dually, in a simplicial polyhedron (every facet a
triangle) `F = 2V - 4` and `E = 3V - 6`. -/
theorem simplicial_faces {V E F : ℤ}
    (heuler : V - E + F = 2) (hsimp : 3 * F = 2 * E) :
    F = 2 * V - 4 := by linarith

theorem simplicial_edges {V E F : ℤ}
    (heuler : V - E + F = 2) (hsimp : 3 * F = 2 * E) :
    E = 3 * V - 6 := by linarith

/-- A simplicial polyhedron with 39 faces would need a
non-integer vertex count from `F = 2V - 4` parity: 39 is odd,
`2V - 4` is even.  So a 39-face example is not simplicial. -/
theorem thirty_nine_not_simplicial {V : ℤ} : (39 : ℤ) ≠ 2 * V - 4 := by
  omega

/-- Likewise 38 faces is compatible with simplicial parity:
`38 = 2 * 21 - 4`. -/
theorem thirty_eight_simplicial_parity : (38 : ℤ) = 2 * 21 - 4 := by
  norm_num

/-- Known small cells from the search, as an ordering shadow:
cube 6 < rhombic dodecahedron 12 < truncated octahedron 14
< diamond 16 < hill-climb best 36 < 38 < 39. -/
theorem search_ordering : (6 : ℤ) < 12 ∧ (12 : ℤ) < 14 ∧
    (14 : ℤ) < 16 ∧ (16 : ℤ) < 36 ∧ (36 : ℤ) < 38 ∧
    (38 : ℤ) < 39 := by
  norm_num

/-- Scale arithmetic: exceeding 38 faces means at least 39;
a simple 39-face cell has average facet sides `222 / 39`,
between 5 and 6. -/
theorem scale_window : (38 : ℤ) + 1 = 39 ∧
    (5 : ℝ) < 222 / 39 ∧ (222 : ℝ) / 39 < 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem main_subcase :
    (∀ p : Vec, (0, 0, 0) ∈ halfSpace p) ∧
    (∀ p : Vec, 2 * dot (p.1 / 2, p.2.1 / 2, p.2.2 / 2) p = normSq p) ∧
    ((2 * 39 - 4 : ℤ) = 74 ∧ (3 * 39 - 6 : ℤ) = 111) ∧
    (∀ V : ℤ, (39 : ℤ) ≠ 2 * V - 4) := by
  exact ⟨origin_mem_halfSpace, midpoint_on_bisector, simple_39,
    fun V => thirty_nine_not_simplicial⟩

#print axioms dot_comm
#print axioms dot_add_left
#print axioms normSq_nonneg
#print axioms normSq_eq_zero
#print axioms origin_mem_halfSpace
#print axioms midpoint_on_bisector
#print axioms midpoint_mem_halfSpace
#print axioms neighbour_not_mem
#print axioms halfSpace_segment
#print axioms midpoint_normSq
#print axioms separation_dot_le_half
#print axioms euler_vertices
#print axioms facet_edge_bound
#print axioms vertex_edge_bound
#print axioms edges_for_39_faces
#print axioms simple_vertices
#print axioms simple_edges
#print axioms simple_38
#print axioms simple_39
#print axioms facet_side_sum_lt
#print axioms not_all_facets_hexagonal
#print axioms simplicial_faces
#print axioms simplicial_edges
#print axioms thirty_nine_not_simplicial
#print axioms thirty_eight_simplicial_parity
#print axioms search_ordering
#print axioms scale_window
#print axioms main_subcase

end StereohedronSubcases
