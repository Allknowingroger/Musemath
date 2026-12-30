# e-det-dyn-conn — non-progress subcases (entry 515)

Own explicit definitions, explicitly non-progress; deterministic
fully dynamic connectivity with polylogarithmic worst-case update
time is untouched. No algorithm, data structure, running time, or
lower bound is formalised.

Proved: reachability basics (`reach_refl`, `reach_step`,
`reach_trans`, `reach_symm`); insertion never destroys and
deletion never creates reachability (`reach_mono`,
`reach_of_delete`, `reach_insertEdge`); the inserted edge connects
its endpoints (`reach_insertEdge_self`); exact effect of one
insertion — new reachability goes through the inserted edge, so
at most the two endpoint components merge
(`reach_insertEdge_iff`, `reach_insertEdge_of_reach_left`), and
inserting an already-connected pair changes nothing
(`reach_insertEdge_of_reach`); bounded-step reachability is
monotone, composes with budgets adding, and doubles
(`reachN_mono`, `reachN_trans`, `reachN_double`), matches
unbounded reachability (`reach_of_reachN`,
`exists_reachN_of_reach`), and is preserved by insertion at the
same budget (`reachN_insertEdge`). `main_subcase` combines these.

Side probes (not formalised, dynconn120_search.py):
spanning-forest maintenance by replacement-edge search on random
graphs with random edge toggles, 20 trials × 200 updates. Mean
replacement scans 27.7 / 74.9 / 141.2 / 359.6 at
n = 50 / 100 / 200 / 400 (about 2n edges), maxima up to 930,
mean BFS visited up to 234.3. An adversarial path graph forces
scanning all 1176 / 4851 / 19701 non-tree edges inside one half
before concluding a split at n = 100 / 200 / 400. Incremental
union-find find depth averaged 1.706 / 1.842 at n = 1000 / 10000
(max 4 / 6), but deletions are the hard direction. No
polylogarithmic deterministic method and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
