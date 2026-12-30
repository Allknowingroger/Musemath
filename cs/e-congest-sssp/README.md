# e-congest-sssp — non-progress subcases (entry 505)

Own explicit definitions, explicitly non-progress; exact SSSP in
Õ(√n + D) CONGEST rounds is untouched. No distributed algorithm
and no lower bound is given.

Proved: walks with hop count and weighted cost. A labelling with
`d s = 0` satisfying the Bellman inequalities `d v ≤ d u + w u v`
lower-bounds every walk cost from the source (`bellman_le_walk`,
`bellman_le_edge`). Flooding reachability within `R` rounds is a
walk of at most `R` hops: monotone in `R`, zero rounds iff source
equals target, and one extra round crosses one edge
(`reachIn_mono`, `reachIn_zero_iff`, `reachIn_succ_of_adj`). On a
path, vertex `n` is reached in exactly `n` rounds and not fewer
(`path_reachIn`, `path_not_reachIn_lt`) — the diameter term is
unavoidable. Injective `b`-bit encodings distinguish at most `2^b`
values (`card_le_pow_of_injective_encode`), the CONGEST bandwidth
shadow. `main_subcase`.

Side probes (not formalised, congest110_search.py): BFS flooding on
random weighted graphs needed about 4 rounds at n = 100–900, far
below √n, while a path needs D = n − 1 rounds; distance labels up
to weight 10^9 need about 30 bits. No Õ(√n + D) exact algorithm
and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 8
hits path/repo only (data/catalogue/atlas mirrors), no `proofs/`
path (no bodies read, nothing used or copied). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless. Nothing upstream.
