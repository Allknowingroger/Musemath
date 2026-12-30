# e-erdos-girth — non-progress subcases (entry 549)

Own explicit definitions, explicitly non-progress; the
Erdős girth conjecture (girth at least `2k + 1` with
`Ω(n ^ (1 + 1/k))` edges) is untouched. No extremal
construction and no upper bound is given. Catalogue known:
true for `k = 1, 2, 3, 5`; best general exponent
`1 + 2 / (3k - 3 + ε)`.

Proved: neighbours of a vertex are independent in a
triangle-free graph (`neigh_not_adj_of_triangleFree`);
distinct vertices have at most one common neighbour in a
`C4`-free graph (`card_common_le_one`); ordered adjacent
pairs are counted by the degree sum
(`card_ordered_pairs_eq_sum_degree`); vertices of at least
and at most average degree exist
(`exists_degree_ge_average`, `exists_degree_le_average`);
walks in a subgraph are walks in the graph and concatenate
(`walk_mono`, `walk_append`); distance layers change by at
most one across an edge (`layer_adj_both`) and partition a
ball (`ball_card_eq_sum_layers`); the Moore geometric sum
identity (`moore_geom_sum`); projective-plane incidence
counts satisfy `2 * m ^ 2 ≤ n ^ 3` (`incidence_counts`);
scale arithmetic (`le_sq_of_sq_le_cube`,
`girth_scale_arith`); `main_subcase` combines the
triangle/`C4` facts.

GitHub all-search exact ID/title metadata only:
variant-crowded at variant level — a variant proof path
`proofs/e-erdos-girth.R1.H1.lean` and a reductions path on
upstream main by path metadata only, no exact-ID proof path;
upstream exact-ID issue search 2 non-matching results
counted only, titles not printed; all-GitHub 0, exact-title
0, repositories 0, code 13 hits path/repo only. No bodies
read, nothing copied. Musemath-only regardless. Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms standard subsets as
printed in the Lean file.
