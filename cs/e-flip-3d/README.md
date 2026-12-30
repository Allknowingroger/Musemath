# e-flip-3d — non-progress subcases (entry 546)

Own explicit definitions, explicitly non-progress; whether
the flip graph of tetrahedralisations of every finite set of
points in `R^3` in general position (2-to-3 bistellar flips,
all points used) is connected is untouched. No connectivity
proof and no disconnected example in general position is
given. Catalogue known: connected in the plane; disconnected
examples in higher dimensions.

Proved, for abstract tetrahedralisations as finite sets of
4-element vertex sets and a flip replacing two tetrahedra by
three (or conversely) over a common remainder: a tetrahedron
has 4 faces and 6 edges (`card_faces_of_card_four`,
`card_edges_of_card_four`); at most `n.choose 4` tetrahedra
use vertices from an `n`-set (`card_le_choose_four`); face
incidences double-count (`sum_faces_eq`), totalling `4|T|`
(`sum_faces_eq_four_mul`); the boundary/interior arithmetic
`4T = 2I + B`, `F = I + B` with Euler `V - E + F - T = 1`
forces `B = 2E - 2V - 2T + 2` (`boundary_of_euler`); flips
are symmetric and irreflexive (`flip_symm`, `not_flip_self`),
change the tetrahedron count by exactly one (`card_flip`),
hence flip its parity (`parity_flip`); total volume is
preserved when the two sides of the bipyramid have equal
volume (`sum_flip`); the used vertex set is preserved when
both sides use the same vertices (`biUnion_flip`); and flip
reachability is an equivalence relation (`reach_refl`,
`reach_trans`, `reach_symm`, `reach_equivalence`), so flip
components partition the tetrahedralisations.
`main_subcase` combines symmetry, parity and reachability.

Side probes (not formalised, flip151_search.py): exact
enumeration of tetrahedralisations (disjoint tetrahedra
filling the convex hull, all points used; interior overlap
tested by linear programming) and their 2-to-3 flip graphs.
Random point sets were connected in every trial: 4-6
tetrahedralisations at `n = 6`, 17-25 at `n = 7`, 133-154 at
`n = 8`; moment-curve sets 25 (`n = 7`) and 138 (`n = 8`),
perturbed cube corners 128, all connected. Degenerate sets
were disconnected: octahedron plus centre (centre perturbed
only) had components 13,2,2,2,2,2,2 and a triangular prism
plus interior point had components 4,4,4,4,4,4,1,1 — both
have coplanar quadruples, so they are not in general
position. Perturbing every point restored connectivity in
all six trials (19-26 tetrahedralisations, one component),
as did random sets with two interior points (126-131, one
component). No connectivity proof and no general-position
counterexample found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0,
repositories 0 exact; the plain code query tokenised into
unrelated hits (path/repo only seen), so repo-qualified code
search was used: upstream 1 hit, the data path
`data/cs_lean.json`, and `"e-flip-3d.lean"` 1 hit, a dossier
mirror; no `proofs/` path. Non-duplicate, not crowded by
exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs
read, nothing copied, no rate limit hit. Nothing upstream.
