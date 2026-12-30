import Mathlib.Tactic

/-!
# DNA tiles, truncated octahedron bond types: subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`dna-tiles-truncated-octahedron-bond-types`.  Elementary counting
subcases only, for the truncated-octahedron graph (24 vertices,
36 edges, degree 3, 6 square and 8 hexagonal faces) and for
assignments of bond types to its edges: handshake/Euler/face-side
counting, pigeonhole reuse of 14 bond types over 36 edges, proper
edge-colouring bounds (at least 3 types at a degree-3 vertex, each
colour class a matching of at most 12 edges, so 3 types would have
to be tight), bipartite part sizes, and tile-triple counting.
They do not decide whether 14 DNA bond types can build a truncated
octahedron under the posed tile-assembly rules, which are not
formalised here.
-/

namespace DnaTilesSubcases

open Finset

/-- Vertex, edge and face counts of the truncated octahedron. -/
theorem counts : 24 + 14 = 36 + 2 ∧ 6 + 8 = 14 := by decide

/-- Euler characteristic shadow: `V - E + F = 2` forces `F = 14`
from `V = 24`, `E = 36`. -/
theorem euler_faces {F : ℤ} (h : 24 - 36 + F = 2) : F = 14 := by omega

/-- Handshake: 24 vertices of degree 3 give degree sum 72 = 2E. -/
theorem handshake {E : ℕ} (h : 2 * E = 24 * 3) : E = 36 := by omega

/-- Face sides: 6 squares and 8 hexagons have 72 sides in total,
twice the edge count. -/
theorem face_sides : 6 * 4 + 8 * 6 = 2 * 36 := by decide

/-- Average degree is exactly 3. -/
theorem average_degree : (72 : ℚ) / 24 = 3 := by norm_num

/-- Pigeonhole: 36 edges with 14 bond types cannot have every type
used at most twice; some type is used at least three times. -/
theorem pigeonhole_reuse {c : Fin 14 → ℕ} (hsum : ∑ i, c i = 36) :
    ∃ i, 3 ≤ c i := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hle : ∑ i, c i ≤ ∑ _i : Fin 14, 2 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
  simp at hle
  omega

/-- Reuse excess: 36 edge slots over 14 types leave 22 slots beyond
one use of each type. -/
theorem reuse_excess : 36 - 14 = 22 := by decide

/-- If every one of the 14 types is used, the average use is 18/7. -/
theorem average_use : (36 : ℚ) / 14 = 18 / 7 := by norm_num

/-- A proper edge colouring needs at least 3 types: the three edges
at a degree-3 vertex all differ. -/
theorem proper_needs_three {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : 3 ≤ ({a, b, c} : Finset ℕ).card := by
  have h1 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  omega

/-- A matching on 24 vertices has at most 12 edges. -/
theorem matching_bound {m : ℕ} (h : 2 * m ≤ 24) : m ≤ 12 := by omega

/-- Three proper colour classes covering 36 edges, each a matching
of at most 12 edges, must each have exactly 12 edges. -/
theorem three_colour_tight {x y z : ℕ} (hx : x ≤ 12) (hy : y ≤ 12)
    (hz : z ≤ 12) (hsum : x + y + z = 36) :
    x = 12 ∧ y = 12 ∧ z = 12 := by omega

/-- Fourteen types are far above the graph-colouring lower bound:
14 - 3 = 11 spare types over a proper 3-edge-colouring. -/
theorem spare_types : 14 - 3 = 11 := by decide

/-- Bipartite parts of the permutahedron model have 12 vertices
each; every edge crosses, so no edge lies inside a part. -/
theorem bipartite_parts : 12 + 12 = 24 ∧ 12 * 3 = 36 := by decide

/-- Permutations of four elements: 24 vertices; adjacent swaps in
three positions give three classes of 12 edges. -/
theorem permutahedron_counts : Nat.factorial 4 = 24 ∧ 3 * 12 = 36 := by
  decide

/-- Unordered triples of distinct bond types from 14 types. -/
theorem tile_triples : Nat.choose 14 3 = 364 := by decide

/-- Ordered triples of distinct bond types from 14 types. -/
theorem ordered_triples : 14 * 13 * 12 = 2184 := by decide

/-- With 24 tiles and at most 14 bond types, if each tile type is
determined by its unordered incident triple, tile types are at most
24 in number and at most 364 triples are available: no counting
obstruction from triples alone. -/
theorem triple_no_obstruction : 24 ≤ 364 ∧ 14 ≤ 36 := by decide

/-- Face-type coincidence: 14 faces (6 squares, 8 hexagons) equals
the 14 bond types asked about; squares are 3/7 of faces. -/
theorem face_fractions : (6 : ℚ) / 14 = 3 / 7 ∧ (8 : ℚ) / 14 = 4 / 7 := by
  norm_num

/-- Edge-to-vertex ratio 3/2; edge-to-face ratio 18/7. -/
theorem ratios : (36 : ℚ) / 24 = 3 / 2 ∧ (36 : ℚ) / 14 = 18 / 7 := by
  norm_num

/-- If a bond type is used on a matching only (proper colouring),
14 types could cover up to 14 * 12 = 168 edge slots, well above 36. -/
theorem matching_capacity : 36 ≤ 14 * 12 := by decide

/-- Scale arithmetic for the search values. -/
theorem scale_window : 6 + 8 = 14 ∧ 36 = 3 * 12 ∧ 24 = 2 * 12 ∧
    14 < 24 ∧ 24 < 36 := by decide

/-- Main subcase: counting shadows assembled. -/
theorem main_subcase {c : Fin 14 → ℕ} (hsum : ∑ i, c i = 36) :
    (∃ i, 3 ≤ c i) ∧ 6 * 4 + 8 * 6 = 2 * 36 ∧
      Nat.choose 14 3 = 364 := by
  exact ⟨pigeonhole_reuse hsum, face_sides, tile_triples⟩

#print axioms counts
#print axioms euler_faces
#print axioms handshake
#print axioms face_sides
#print axioms average_degree
#print axioms pigeonhole_reuse
#print axioms reuse_excess
#print axioms average_use
#print axioms proper_needs_three
#print axioms matching_bound
#print axioms three_colour_tight
#print axioms spare_types
#print axioms bipartite_parts
#print axioms permutahedron_counts
#print axioms tile_triples
#print axioms ordered_triples
#print axioms triple_no_obstruction
#print axioms face_fractions
#print axioms ratios
#print axioms matching_capacity
#print axioms scale_window
#print axioms main_subcase

end DnaTilesSubcases
