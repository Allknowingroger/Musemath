# splay-sequential-constant — non-progress subcases (entry 519)

Own explicit definitions, explicitly non-progress; the sequential
access constant for splay trees (catalogue known: between `4n` and
`5.5n` rotations) is untouched. No sequential-access upper bound,
lower-bound family, or exact constant is formalised.

Proved: rotations preserve inorder sequence and size
(`Tree.inorder_rotateRight/Left`, `Tree.size_rotateRight/Left`,
`Tree.inorder_length`); bringing a node at depth `d` to the root
takes exactly `d` single rotations in the depth model
(`rotationsToRoot_eq`); total cost bounds from per-access depth
caps/floors (`totalCost_le_of_forall_le`,
`le_totalCost_of_forall_ge`, `sequential_total_le`); sequential
access visits `n` distinct keys (`sequential_length`,
`sequential_nodup`); static chain depths sum quadratically,
`2 * ∑ i < n, i = n * (n - 1)` (`chain_depth_sum`), and chain depth
is unbounded (`chain_depth_unbounded`); arithmetic of the known
constants (`constants_gap`, `constants_le`). `main_subcase`
combines these.

Side probes (not formalised, splay124_search.py): exact splay
simulation, sequential access ratios at `n = 1000`: right chain
forward `0.999`, left chain forward `4.374`, balanced `2.401`,
random BST mean `2.530` (20 trials); at `n = 10000`: left chain
`4.411`, balanced `2.335`, random mean `2.554`. Repeated forward
passes on the right chain at `n = 1000` cost `999, 4374, 4374`.
Exact maxima over insertion permutations for `n = 2..8`:
`2, 4, 8, 10, 14, 18, 22` rotations. No improved constant and no
lower-bound proof found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 11 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors, own Musemath mention), no `proofs/`
path. Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
