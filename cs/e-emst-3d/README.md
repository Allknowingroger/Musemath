# e-emst-3d — non-progress subcases (entry 531)

Own explicit definitions, explicitly non-progress; exact Euclidean
MST in near-linear time in dimension `d ≥ 3` is untouched
(catalogue known roughly `n^{4/3}` polylog in `ℝ³`,
`n^{2-2/(⌈d/2⌉+1)+ε}` in higher dimensions). No near-linear
algorithm, candidate-edge construction, or lower bound is formalised.

Proved: abstract edge-set weight basics (`weight_empty`,
`weight_singleton`, `weight_nonneg`); the exchange step — replacing
an edge by a no-heavier one does not increase weight
(`weight_exchange_le`, cut/cycle property shadow); a minimum-weight
crossing edge exists in any nonempty finite crossing set
(`exists_min_crossing`, Prim step shadow); a minimum-weight
candidate tree exists in any finite nonempty family (`exists_mst`);
diameter bound `weight ≤ card * D` and its `n - 1` form
(`weight_le_card_mul`, `weight_le_pred_mul`); scaling
(`weight_smul`); complete-graph pair count `n.choose 2`
(`card_pairs`, `choose_two_eq`, `complete_edges_gt`); metric basics
and translation invariance (`dist_self_eq`, `dist_symm`,
`dist_triangle'`, `dist_nonneg'`, `dist_translate`); one-dimensional
gap telescoping (`gaps_telescope`, `gaps_nonneg_of_mono`); unit-edge
weight (`weight_unit`). `main_subcase` combines these.

Side probes (not formalised, emst136_search.py): exact Prim
`O(n^2)` timings 0.45–32.57 ms for `n = 50–400` in dimensions 3/5;
MST weight `/ n^{(d-1)/d}` about 0.68–0.72 (`d = 3`) and
0.79–0.82 (`d = 5`); the `k`-nearest-neighbour graph contained the
exact MST in all trials at `k = 8` and nearly all at `k = 5`, but
rarely at `k = 3` for larger `n`; `4 × 4 × 4` grid MST weight
exactly 63; clustered points' MST weight grew with spread. No
near-linear exact algorithm and no lower bound found — the
`k`-NN containment is empirical only, with no worst-case guarantee.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(2 non-matching counted only); code 11 hits path/repo only
(dossier/data/atlas mirrors), no `proofs/` path. Non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
