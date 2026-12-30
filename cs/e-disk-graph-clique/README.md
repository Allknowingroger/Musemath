# e-disk-graph-clique — non-progress subcases (entry 573)

Own explicit definitions, explicitly non-progress; the posed
question — whether maximum clique in disk graphs with arbitrary
radii is polynomial or NP-hard (catalogue known: an EPTAS, XP in
the number of distinct radii, polynomial for nearly-equal radii)
— is untouched. No polynomial algorithm and no hardness result
is proved.

Proved: adjacency is symmetric (`adj_symm`); empty and singleton
cliques, monotonicity under subsets (`clique_empty`,
`clique_singleton`, `clique_mono`); a common point of all disks
in a set makes it a clique (`clique_of_common_point`), in
particular centres within `R` of a point with radii at least `R`
(`clique_of_centres_near`); a largest clique exists
(`exists_max_clique`) and every clique has at most `n` members
(`clique_card_le`); pairwise disjoint disks allow only trivial
cliques (`card_le_one_of_pairwise_disjoint`); centre containment
and disk containment give adjacency (`adj_of_centre_mem`,
`adj_of_contains`); equal radii adjacency is centre distance at
most `2R` (`adj_equal_radii`); translation and nonnegative
scaling preserve cliques (`clique_translate`, `clique_smul`); a
proper colouring with `m` colours bounds clique size by `m`
(`card_le_of_colouring`); a clique through `i` has at most one
more member than `i` has neighbours (`card_le_one_add_degree`);
pairwise intersecting intervals have a common point, the
one-dimensional Helly shadow (`interval_helly`); distinct-radii
XP scale arithmetic (`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 8 hits, path/repo only (upstream data path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata. No bodies/code/diffs/handoffs read, nothing
copied, nothing inadvertently seen. Musemath-only regardless.
Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext, Quot.sound] for `scale_window` and exactly
[propext, Classical.choice, Quot.sound] for the other fifteen
printed theorems.
