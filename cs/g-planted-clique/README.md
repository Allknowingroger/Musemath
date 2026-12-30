# g-planted-clique — non-progress subcases (entry 514)

Own explicit definitions, explicitly non-progress; the planted
clique conjecture (no polynomial-time recovery/detection of a
`k = o(√n)` clique planted in `G(n, 1/2)`) is untouched. No
algorithm, running time, probability, or lower bound is formalised.

Proved: clique basics (`clique_empty`, `clique_singleton`,
`clique_subset`, `clique_pair`); planting a clique on `P` makes `P`
a clique and only adds edges (`planted_isClique`, `plant_mono`,
`clique_mono`); independent sets are cliques in the complement
relation (`independent_compl_clique`) and meet any clique in at most
one vertex (`card_inter_le_one`); planting never decreases degrees
(`degree_plant_ge`), vertices in `P` have degree at least `|P| - 1`
after planting (`degree_plant_mem_ge`), and degrees over a clique
sum to at least `|S|(|S| - 1)` (`sum_degree_clique_ge`); strict
degree separation would identify `P` (`degree_separation`); the
number of `k`-subsets is `Nat.choose` (`card_powersetCard`).
`main_subcase` combines the planting facts.

Side probes (not formalised, planted119_search.py): degree,
spectral and greedy recovery on `G(n,1/2)` with a planted `k`-clique,
30 trials each. At `n = 400` spectral top-`k` overlap was
`0.05`/`0.11` at `k/√n = 0.5`/`1.0`, jumping to `0.92` at `1.5` and
`1.00` at `2.0`; degree overlap stayed below `0.87` even at
`k/√n = 3`. Exact clique numbers at `n = 16` averaged `4.65`
unplanted and `5.45` with a planted `5`-clique. The expected number
of `k`-cliques in `G(n,1/2)` drops below `1` at `k = 10`/`16`/`22`
for `n = 100`/`1000`/`10000`, far below `√n`. No sub-`√n` recovery
method and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
