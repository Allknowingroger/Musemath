# e-volume-randomized-gap — non-progress subcases (entry 516)

Own explicit definitions, explicitly non-progress; whether any
LCL has randomized VOLUME complexity in `[√log n, log n)` is
untouched. No LCL, local algorithm, query model, or lower bound
is formalised.

Proved: tower/log* scale basics (`tower_pos`, `succ_le_two_pow`,
`le_tower`, `tower_mono`, `tower_succ_eq`); gap scale nonempty
(`sqrt_gap`: for `L ≥ 16`, `1 < √L < L` and `(√L)^2 ≤ L`);
ball-volume growth `(d+1)^r` and composition (`ball_volume_le`,
`ball_volume_comp`); parity adversary — flipping one unqueried
bit flips parity (`parity_flip`); decreasing priority chains
(`chain_length_le`); error amplification arithmetic
(`error_amplification`, `error_lt`). `main_subcase` combines
these.

Side probes (not formalised, volume121_search.py): at
`n = 2^1024`, `log n = 1024`, `√log n = 32`, `log* n = 5`; tree
ball volumes grow exponentially in radius (degree 4: 4373 at
radius 7); local-minima influence volume on random graphs
averaged 9.75 / 38.62 / 21.69 / 165.24 at the tested densities;
downhill walks on cycles averaged under one step. No LCL in the
gap and no proof that none exists found. Disclosure: first probe
run overflowed computing `2^1024` as a float, replaced by
exponent arithmetic.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (3 non-matching counted only, titles not printed),
all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(2 non-matching counted only), code 9 hits path/repo only
(upstream data path, dossier/data/atlas mirrors, unrelated
repositories), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
