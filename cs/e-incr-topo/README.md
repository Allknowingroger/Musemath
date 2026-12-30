# e-incr-topo — non-progress subcases (entry 544)

Own explicit definitions, explicitly non-progress; whether
incremental topological ordering can be maintained in
near-linear total time is untouched. No incremental
algorithm and no total-time lower bound is given. Catalogue
known: `Õ(m^{4/3})` randomised and `O(m^{3/2})`
deterministic total time, and `m^{1+o(1)}` for cycle
detection only.

Proved, for a position function `pos : V → ℕ` respecting
every edge (`TopoOrder`): no self-loops or directed
2-cycles (`no_self_loop`, `no_two_cycle`); positions
increase along directed paths, so reachability is
antisymmetric for distinct positions (`pos_le_of_reach`,
`pos_lt_of_edge_reach`, `reach_antisymm`); inserting a
forward edge preserves the order, the free case of
incremental maintenance (`topo_insert_forward`), while
inserting `u → v` when `v` already reaches `u` makes a
topological order impossible, the cycle-detection
obstruction (`no_topo_of_reach_insert`); the affected
region of a backward insertion lies in the position window
`[pos v, pos u]` and is empty for a forward insertion
(`affected_pos_window`, `affected_empty_of_forward`,
`mem_affected_of_reach_le`); a finite nonempty graph with a
topological order has a source and a sink
(`exists_source`, `exists_sink`); vertices with distinct
positions in an interval number at most the interval length
plus one, bounding any affected region
(`card_le_interval`); swapping two positions keeps them
distinct (`injective_swap_pos`); and `m ≤ m^2 ≤ m^3` for
`m ≥ 1` (`scale_window`). `main_subcase` combines forward
insertion, a source, and the empty affected region.

Side probes (not formalised, incr149_search.py):
affected-region insertion on random DAG insertions gave
mean total affected 254.6/806.2/2417.0 at
`(n, m) = (100, 500)/(200, 2000)/(400, 8000)`, under one
affected vertex per insertion on average; adversarial
backward chain and backward matching insertions were also
cheap (total affected equal to the number of insertions,
reordering makes each next insertion free), while
cycle-creating backward insertions against a forward chain
each force a `Θ(n)` detection scan, `Θ(n^2)` visits over
`n - 1` rejected insertions. No near-linear total-time
algorithm and no lower bound found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0,
repositories 0; code 10 hits path/repo only (upstream
statement path, dossier/data/atlas mirrors), no `proofs/`
path. Non-duplicate, not crowded by exact search, no proof
on main by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen, no rate limit hit. Nothing upstream.
