# e-det-mis-log — non-progress subcases (entry 496)

Own explicit definitions, explicitly non-progress; deterministic
maximal independent set in O(log n) LOCAL rounds is untouched. No
distributed algorithm, round bound, or lower bound is given.

Proved: `independent_empty`, `independent_singleton`,
`independent_subset`, `independent_insert` (insertion
characterisation), `independent_union` (no cross edges);
`maximal_dominating` and `maximal_iff` (maximal iff independent and
dominating); `exists_maximal_superset` (every independent set in a
finite loopless symmetric graph extends to a maximal one, by
maximum-cardinality extension) and `exists_maximal`;
`localMin_independent` (strict local minima of an identifier
labelling — one round of parallel ID-order greedy — form an
independent set); `exists_localMin` (a global-minimum identifier is
a local minimum, so one round joins somebody);
`card_le_one_of_clique`; `maximal_eq_univ_of_edgeless`;
`main_subcase`.

Side probes (not formalised, mis101_search.py): parallel ID-order
greedy took n/2 rounds on paths/cycles with monotone identifiers
(512 rounds at n = 1024), but mean about 3.1 rounds with random
identifiers there, mean 4.12 on a 64 × 64 grid, mean 5.10 (max 6)
on matching-union graphs with n = 5000 and degree about 10, and
mean 3.90 on G(n,p) with n = 1000, p = 0.005. That deterministic
rule is worst-case linear; no O(log n) deterministic algorithm or
lower bound was found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, data/catalogue/atlas
mirrors), no proofs/ path; non-duplicate, not crowded by exact
search. Nothing upstream.
