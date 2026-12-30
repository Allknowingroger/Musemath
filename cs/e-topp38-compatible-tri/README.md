# e-topp38-compatible-tri — non-progress subcases (entry 541)

Own explicit definitions, explicitly non-progress; the
compatible triangulations conjecture is untouched. No
compatibility theorem, common refinement or flip sequence is
given. Catalogue known: true for at most three interior
points, verified for `n ≤ 8`, double-circle and generalised
double-circle cases (2025).

Proved, for an abstract crossing relation on segments with
`Noncrossing Cross S` meaning no two distinct members cross,
and `MaximalNoncrossing` adding that every outside segment
crosses some member: noncrossing families restrict to
subfamilies (`noncrossing_subset`); the common part of two
families is noncrossing (`noncrossing_inter`); empty and
singleton families are noncrossing; common edges number at
most either family (`card_inter_le_left/right`) with the
union–intersection counting identity
(`card_union_add_card_inter`); crossing pairs between two
families number at most the product of their sizes
(`card_crossingPairs_le`); a maximal noncrossing family
contains every segment crossing none of its members
(`mem_of_maximal_of_not_cross`); a flip replacing one
diagonal by another preserves cardinality (`flip_card`).
Counting shadows: edge and triangle counts `3n - 3 - h` and
`2n - 2 - h` (`edge_count`, `triangle_count`), the
three-sides relation `3T = 2I + h` parity
(`three_mul_triangles`), convex counts `n - 3` diagonals and
`n - 2` triangles (`convex_counts`), interior diagonals
`3n - 3 - 2h` (`interior_diagonals`), and a vertex of degree
at most five from average degree below six
(`exists_degree_le_five`). `main_subcase` combines the
common-part facts.

Side probes (not formalised, tri146_search.py): exact
triangulation enumeration by noncrossing edge sets of the
forced size — convex hexagon 14 triangulations, common edges
min 6 mean 6.857, crossings between pairs mean 3.495 max 7;
convex heptagon 42, common min 7 mean 8.106, crossings mean
5.496 max 12; random point sets `n = 6, 7` (three trials
each) 9–36 triangulations with common-edge minima 6–10;
ring-plus-centre `m = 5, 6` gave 11 and 36 triangulations.
Disclosure: a first backtracking enumeration was too slow and
was killed, replaced by the bounded version; its
ring-7-plus-centre case timed out at 120 s and is not used.
No compatibility proof and no counterexample found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code 15 hits path/repo only, including a variant proof
path `proofs/e-topp38-compatible-tri.R1.H2.lean`, a statement
path and a reductions path on upstream main, plus
dossier/data/atlas mirrors. Variant-crowded at variant level,
no exact-ID proof path; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied. Nothing
upstream.
