# e-incr-topo — non-progress subcases (entry 544)

Explicitly non-progress; own explicit definitions, not claimed
as the posed target. Incremental topological ordering in
near-linear total time is untouched.

Proved: no self-loops or directed 2-cycles under a
topological order; positions increase along directed paths
and reachability is antisymmetric; inserting a forward edge
preserves the order, while inserting `u → v` when `v`
already reaches `u` makes a topological order impossible;
the affected region of a backward insertion lies in the
position window `[pos v, pos u]` and is empty for a forward
insertion; finite nonempty ordered graphs have a source and
a sink; distinct positions in an interval number at most
the interval length plus one; swapping two positions keeps
them distinct; `m ≤ m^2 ≤ m^3` for `m ≥ 1`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub 0, exact-title 0, repositories 0,
code 10 hits path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path.
Non-duplicate, not crowded by exact search; Musemath-only
regardless. No bodies read, nothing copied. Nothing upstream.
