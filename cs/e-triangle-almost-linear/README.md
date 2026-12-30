# e-triangle-almost-linear — non-progress subcases (entry 529)

Own explicit definitions, explicitly non-progress; triangle
detection in `(n+m)^{1+o(1)}` time is untouched (catalogue known
`O(m^{2ω/(ω+1)}) ≈ m^{1.41}`; sparse graphs need the
`m^{4/3}`-type barrier broken). No algorithm, running-time bound,
or lower bound is formalised.

Proved: triangle vertices are distinct (`triangle_ne`) and
triangles permute (`triangle_perm`); a triangle exists iff some
edge has a common neighbour (`exists_triangle_iff_common`), and
triangle-freeness is exactly no edge having a common neighbour
(`no_triangle_iff`); neighbourhood membership and no self-loop
(`mem_neigh`, `not_mem_neigh_self`); degree at most `|V| - 1`
(`degree_le`); degrees sum to the ordered adjacency count
(`sum_degree_eq_ordered`); a proper two-colouring excludes
triangles (`no_triangle_of_two_colour`); three distinct vertices
of a complete graph form a triangle (`triangle_of_complete`);
orientation pair-check shadow: outdegrees bounded by `D` give
`∑ out² ≤ D ∑ out` (`sum_sq_le_of_le`) and `choose d 2 ≤ d²`
(`choose_two_le_sq`); catalogue constants arithmetic
(`constants_window`). `main_subcase` combines these.

Side probes (not formalised, triangle134_search.py):
degree-orientation pair-checks on random graphs, checks/m rising
0.30 (n=100, p=0.02) to 5.37 (p=0.2), mean max outdegree well
below `√(2m)` at these sizes; cliques `K_k` have triangles/m
growing to 10.00 at k=32, so listing all triangles is not
almost-linear in m (detection is not enumeration). No
almost-linear algorithm and no superlinear lower bound found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0 exact (11 non-matching tokenised results counted
only), all-GitHub exact-ID 0, exact-title 0 (simplified title
after a 422 on the braced title), repositories 0; code 10 hits
path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path. Non-duplicate, not crowded by exact
search, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
