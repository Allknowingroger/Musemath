# b2-tcs-0771 — non-progress subcases (entry 538)

Own explicit definitions, explicitly non-progress;
polynomial-time computation of planar treewidth is untouched.
No algorithm and no hardness result is proved.

Proved, with a decomposition shadowed by a family of bags
`B : ι → Finset V` of width at most `w` when every bag has at
most `w + 1` vertices (running-intersection condition not
formalised): width monotonicity (`widthLE_mono`); a bag
containing a set `S` forces `|S| ≤ w + 1`
(`card_le_of_subset_bag`), so a clique in a bag forces
`|S| - 1 ≤ w` (`clique_sub_one_le`); width zero with edge
covering forces no loopless edge (`no_edge_of_width_zero`);
the one-bag decomposition covers all vertices and edges at
width `|V| - 1` (`widthLE_univ`, `coversVertices_univ`,
`coversEdges_univ`); restricting bags to a vertex subset and
passing to fewer edges never increase width or break covering
(`widthLE_restrict`, `coversEdges_mono`); path edge bags
`{i, i + 1}` have size two, width one (`path_bag_card`,
`widthLE_path_bags`); singleton bags have width zero
(`widthLE_singleton`); a `k × k` grid has `k ^ 2` vertices, so
width scale `k` is the square-root scale (`grid_card`,
`grid_width_sq`); `n < 2 ^ n` subset-state shadow
(`lt_two_pow`); bag incidences bounded by bag count times
`w + 1` (`sum_card_le`). `main_subcase` combines these.

Side probes (not formalised, treewidth143_search.py): exact
treewidth by elimination-ordering enumeration — grids
2×2/2×3/2×4/2×5 treewidth 2, 3×3 treewidth 3, path on 9
vertices 1, cycle 2, `K7` 6, `K3,3` 3; sparse random graphs
mean treewidth 2.42 (n = 8) and 2.50 (n = 9), maxima 3.
Subset-state counts `2 ^ n` reach about 10^9 at n = 30 and
10^12 at n = 40 against a square-root width scale; middle-column
separators of `k × k` grids have size `k = √n`. No
polynomial-time algorithm and no hardness route found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code 8 hits path/repo only (upstream data path,
dossier/data/atlas mirrors), no `proofs/` path. Non-duplicate,
not crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
