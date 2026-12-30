# seese-conjecture — non-progress subcases (entry 533)

Own explicit definitions, explicitly non-progress; whether a
decidable MSO theory forces bounded clique-width is untouched
(catalogue known: true under the stronger C2MSO hypothesis, true
for sparse classes, MSO2 version proved by Seese). No MSO theory,
decidability hypothesis or clique-width bound from one is
formalised.

Proved: labelled-graph shadows of the clique-width operations —
disjoint union has no cross edges (`unionAdj_inl_inr`), label join
adds every cross pair between the two classes, is monotone,
symmetric, irreflexive and idempotent (`joinAdj_of_label`,
`joinAdj_mono`, `joinAdj_symm`, `joinAdj_irrefl`,
`joinAdj_idempotent`), relabelling leaves adjacency unchanged and
injective relabelling preserves label equality (`relabel_adj`,
`label_eq_of_relabel_eq`); label classes partition the vertices
and some class has size at least `n / k` in the form
`n ≤ k * max` (`sum_label_class_card`,
`card_le_mul_max_label_class`); neighbourhood profiles across a
cut number at most `2^k`, so more than `2^k` vertices force two
with the same profile (`card_profiles_le`, `exists_same_profile`);
counting shadows: `k^n` labellings, `2^n` subset assignments for
one MSO set variable, `2^q` truth patterns for `q` sentences, and
the type pigeonhole (`card_labellings`, `card_subsets`,
`card_truth_patterns`, `exists_same_type`); complement basics and
a clique meeting an independent set in at most one vertex
(`complAdj_symm`, `adj_or_complAdj`,
`card_inter_le_one_of_clique_independent`). `main_subcase`
combines these.

Side probes (not formalised, seese138_search.py): exact rank-width
by subset DP — 3x3 grid 2, clique K8 1, K4,4 1, path P10 1, cycle
C10 2, random graphs mean about 2 at n = 8 and 2.6 at n = 10;
maximum cut-rank over all cuts grows like n/2 even for paths, so
the decomposition minimum, not the cut maximum, is the width
notion. Disclosure: a first rank-width DP omitted each node's own
cut-rank and wrongly returned 1 for random graphs; fixed and
rerun. No decidable-theory class and no clique-width obstruction
found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
0 exact (22 non-matching tokenised results counted only, titles not
printed), all-GitHub exact-ID 0, exact-title 0, repositories 0
exact (1 non-matching counted only); code 14 hits path/repo only
(dossier/data/atlas mirrors and unrelated repositories), no
`proofs/` path. Non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
