# e-planar-3ec — non-progress subcases (entry 511)

Own explicit definitions, explicitly non-progress; the complexity of
3-edge-colourability of planar graphs of maximum degree 3 is
untouched. No algorithm, complexity bound, planarity argument or
hardness result is proved.

Proved: a proper 3-edge-colouring forces degree at most 3 at every
vertex (`degree_le_three`); each colour class is a matching, so
twice its size is at most the number of vertices
(`two_mul_colour_class_le`); hence `2 * |E| ≤ 3 * |V|` for any
properly 3-edge-colourable loopless graph (`two_mul_card_edges_le`);
an edge incident to at most two other edges can always be coloured
to avoid their colours (`exists_colour_avoiding_neighbours`, the
pendant/bridge extension step); properness restricts to edge subsets
(`proper_restrict`) and is preserved by injective relabelling
(`proper_relabel`); `K₄` has an explicit proper 3-edge-colouring
(`k4_colourable`). `main_subcase` combines these.

Side probes (not formalised, planar116_search.py): exact
backtracking found every prism graph (3–12-gon prisms) and every
dual of a random stacked triangulation (300 instances, dual 8–24
vertices, cubic bridgeless planar) 3-edge-colourable; the Petersen
graph GP(5,2) is not 3-edge-colourable (0 colourings) while GP(5,1)
has 30; random cubic graphs were colourable in 79–80 of 80 trials
at each of n = 10, 14, 18, 22. Disclosure: a first bridged-subcubic
probe attached pendant edges at degree-3 vertices (making degree 4)
and reported non-colourable; it was discarded and replaced by
attaching only where degree < 3, after which all instances were
colourable. No polynomial algorithm and no hardness gap found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
