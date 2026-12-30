# explicit-vertex-expanders — non-progress subcases (entry 526)

Own explicit definitions, explicitly non-progress; explicit vertex
expanders with expansion `d - 2 - δ` are untouched. No explicit
family and no expansion theorem is formalised.

Proved: neighbourhood/boundary membership and disjointness
(`mem_boundary`, `boundary_disjoint`); boundary plus set fits in
the graph (`card_boundary_le`), so `k`-expansion forces
`(k+1) * |S| ≤ n` (`expands_size_le`); neighbourhood monotonicity
and boundary-of-union bounds (`neigh_mono`,
`boundary_union_subset`, `card_boundary_union_le`); empty boundary
iff no edge leaves the set (`boundary_eq_empty_iff`,
`boundary_empty_of_no_edges`); complete-graph boundary is the
complement (`boundary_complete`); degree bound
`|∂S| ≤ d * |S|` (`card_boundary_le_mul_degree`); a singleton's
boundary is its neighbourhood and its expansion is at most its
degree (`boundary_singleton`, `expands_singleton_le_degree`);
clique loss — internal neighbours use degree without contributing
to the boundary, `|∂S| + |S| * (|S| - 1) ≤ d * |S|`
(`extNeigh_add_card_sub_one_le_degree`, `clique_boundary_add_le`),
so an adjacent pair expanding by `k` forces `k + 1 ≤ d`
(`expands_pair_add_one_le_degree`). `main_subcase` combines these.

Side probes (not formalised, expander131_search.py): minimum
`|N(S) \ S| / |S|` over small sets (exact for `|S| ≤ 3`,
clustered/random sampling above) at `|S| = 10` was about 0.2 for
a 64-cycle, 2.1 for the 6-cube, 1.4–1.5 for
Margulis–Gabber–Galil graphs on 64/256 vertices, and 4.4 for a
random near-8-regular graph on 256 vertices (5.0–5.5 for
`|S| ≤ 5`), still below the `d - 2 = 6` scale. A first
random-regular generation attempt failed and was replaced by a
union of random perfect matchings (near-regular, degrees 7–8).
No explicit construction and no obstruction found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0 exact (4 non-matching counted only), all-GitHub
exact-ID 0, exact-title 0, repositories 0; code 12 hits
path/repo only (upstream statement path, dossier/data/atlas
mirrors, own Musemath mentions), no `proofs/` path.
Non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless. Nothing upstream.
