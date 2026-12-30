# e-dfs-nc — non-progress subcases (entry 503)

Own explicit definitions, explicitly non-progress; whether
depth-first search is computable in deterministic NC is untouched.
No parallel algorithm and no lower bound is given.

Proved: a DFS tree abstracted as a parent function with a depth
labelling (root depth 0, depth drops by one along each parent edge,
parent of the root is the root). Iterating the parent map drops depth
by exactly the step count (`depth_anc`), reaches the root in exactly
`depth v` steps (`anc_depth_eq_root`), and never cycles back to the
same vertex (`anc_pos_ne_self`, `parent_ne_self`). The ancestor
relation is reflexive and transitive, the root is an ancestor of every
vertex, depth is monotone along it (`depth_le_of_isAncestor`), and it
is antisymmetric (`eq_of_isAncestor_antisymm`). Every vertex is
reachable from the root along parent edges (`reach_root`), and
discovery/finish intervals nest along ancestor chains
(`interval_nested`, `interval_root`), `main_subcase`.

Side probes (not formalised, dfs108_search.py): iterative DFS on
random digraphs reached mean maximum depth 26.0 / 71.9 at n = 100,
p = 0.02 / 0.05, and 235.7 / 323.4 at n = 400, p = 0.01 / 0.02 — a
constant fraction of n; paths have depth n − 1, directed grids depth
2k − 2. Shuffling neighbour order on a fixed n = 200, p = 0.02 digraph
gave mean maximum depth 126.9 (range 107–140). No NC algorithm and no
lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 11 hits
path/repo only (data/catalogue/atlas mirrors), no `proofs/` path
(no bodies read, nothing used or copied). Verdict: non-duplicate,
not crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
