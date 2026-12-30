# g-tree-edit-distance-quadratic — non-progress subcases (entry 502)

Own explicit definitions, explicitly non-progress; whether
unweighted ordered labelled tree edit distance has an
almost-quadratic-time algorithm is untouched. No algorithm and no
lower bound is given.

Proved: ordered labelled trees with preorder label sequences
(`length_preorder`: preorder length is the tree size); unit-cost
insert/delete/relabel edit distance `ed` between label sequences
(the path-tree case) with `ed_nil_left`/`ed_nil_right`, `ed_self`,
`ed_le_length_add` (`ed xs ys ≤ |xs| + |ys|`),
`length_le_ed_add`/`length_le_ed_add'` and `length_sub_le_ed`
(length-difference lower bound), `count_le_ed_add` and
`count_sub_le_ed` (label-count-difference lower bound),
`ed_cons_self_le` (common head label matched for free),
`ed_cons_le_succ`, `ed_cons_left_le`, `ed_cons_right_le` (one
relabel/insertion/deletion costs at most one more),
`ed_insert_block_le`, `ed_delete_block_le` and
`ed_append_suffix_le` (common suffix does not increase distance);
for trees, `ed_preorder_root_relabel` (root relabel: encoding
distance at most one), `ed_preorder_le` (at most sum of sizes),
`size_sub_le_ed_preorder` (at least size difference), `main_subcase`.

Side probes (not formalised, ted107_search.py): exact Tai-mapping
enumeration on random ordered labelled trees (3 labels) explored a
mean of 30.8 / 203.5 / 1336.1 / 7524.2 complete mappings at
n = 4 / 6 / 8 / 10 nodes (maxima 50 / 416 / 2422 / 11719), mean
distances 3.23 / 5.20 / 7.30 / 8.64. Distinct leftmost-leaf
descendants (keyroot count) averaged 4.4 / 8.7 / 16.6 / 33.2 at
n = 10 / 20 / 40 / 80 random trees, 1 for a 50-node path, 49 for a
50-node star. Path trees reproduced string edit distance in tested
cases; a 7-node star was at distance 10 from a 7-node path with the
same labels. No almost-quadratic algorithm and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 8 hits
path/repo only (data/catalogue/atlas mirrors), no `proofs/` path
(no bodies read, nothing used or copied). Verdict: non-duplicate,
not crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
