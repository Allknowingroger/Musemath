# e-det-exact-matching — non-progress subcases (entry 493)

Own explicit definitions, explicitly non-progress; deterministic
polynomial-time Exact Matching is untouched. No deterministic
algorithm, running-time bound, or hardness result is given. Known
from the statement: randomised polynomial time since
Mulmuley–Vazirani–Vazirani (1987).

Bipartite/permutation model: a perfect matching is a permutation
`σ` of `Fin m` and `redCount red σ` counts rows whose matched edge
is red. Proved: `redCount_le` (count at most `m`);
`redCount_add_blue` (red plus blue counts sum to `m`);
`redCount_not` (colour swap complements the count);
`redCount_const_true`/`redCount_const_false`;
`redCount_eq_card_of_forall`/`redCount_eq_zero_of_forall` and the
converses `forall_of_redCount_eq_card`/
`forall_false_of_redCount_eq_zero` (extremal counts force every
matched edge red, resp. blue); `redCount_mono` (monotone in the red
set); `redCount_col_reindex`/`redCount_row_reindex` (relabelling
invariance); `exists_min_redCount`/`exists_max_redCount`;
`achievable_le`; `gap_example` (achievable counts need not form an
interval: at `m = 2`, counts `0` and `2` occur with `1` impossible,
by `decide +kernel`, disclosed); `main_subcase`.

Side probes (not formalised, exact98_search.py): exhaustive `n = 4`
instances (729 graph/colouring pairs, 604 with a perfect matching)
had 36 with a red-count gap (max gap length 1); random graphs
`n = 10/12/14/16` had gaps in 22/267, 24/214, 11/172, 14/135
instances with a perfect matching, mean red-count width about
2.0–2.3. Bipartite determinant coefficients vanished despite
matchings with `k` red edges in 1477/4796 (`m = 4`), 2241/7387
(`m = 5`) and 2818/10192 (`m = 6`) `(instance, k)` pairs, so signed
counting alone cannot decide the question. A first exhaustive
`n = 6` run was killed as too slow and replaced by the bounded
version above. No deterministic isolation scheme and no lower bound
were found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(1 non-matching counted only), code 13 hits path/repo only
(upstream statement path, dossier/data/atlas mirrors), no `proofs/`
path; non-duplicate, not crowded by exact search. Nothing upstream.
