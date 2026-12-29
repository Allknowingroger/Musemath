# e-topp46-3d-orth-2bend — subcases (entry 452, non-progress)

Stated problem (CS, Lean-check): does every simple graph of maximum
degree at most 6 have a 3D orthogonal grid point-drawing (vertices
at grid points, edges as axis-parallel polylines, internally
disjoint) with at most two bends per edge?  Known from the
statement: true for maximum degree at most 5 (and for K7, K2,2,2,2,
K3,3,3, K6,6); three bends always suffice.  The Lean file uses its
own explicit definitions and is not claimed as a proof of the posed
target; the degree-6 two-bend question is untouched.  What is
formalised is the local geometry: bend budget per edge and the
six-directions degree bound.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (graphs, words, automata, combinatorics, geometry, algorithms,
codes, learning; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs57.log).  Batches
a–c stopped after two consecutive unparseable JSONDecodeError deals
each (6 such deals, no lease identifier saved, disclosed); batch d
dealt legendre-pair-115 (done CS34, skipped), g-conforti-cornuejols,
e-erdos-girth, explicit-vertex-expanders,
g-triangle-removal-quasipolynomial with held_elsewhere/unparseable
deals between; batch e dealt e-topp46-3d-orth-2bend (chosen, kept on
its dealt lease), e-topp38-compatible-tri, e-flip-3d,
one-connected-polyomino-decidable, e-3mfd-homeo-np, then
too_many_leases (leases held across batches); batches f–h stopped
after two too_many_leases errors each.  All 9 non-chosen scout
leases then released ok=True.  Structural candidates analysed and
released with no claim.  othersWorking 0 at lease.  Dead ends incl.
sort-23-elements avoided.

GitHub search (user steer 2026-12-29 19:57/19:58 GMT: search all of
GitHub for each problem; exact ID/title, metadata only): upstream
lefttosolve2/open-math-agents exact-ID search 0 PRs/issues; all-GitHub
exact-ID search 0 PRs/issues, exact-title search 0, repository search
0; code search exact ID 12 hits, path/repo metadata only — upstream
statements/e-topp46-3d-orth-2bend.lean and
reductions/e-topp46-3d-orth-2bend.R1.lean (not read), catalogue/dossier
mirrors elsewhere, and no proofs/ path, so no proof on upstream main
by path metadata and no exact-ID/title PR anywhere: non-duplicate,
not crowded by exact search.  No bodies/code/diffs/handoffs read,
nothing inadvertently seen, nothing copied.

Search (side probes, not formalised except the subcases below;
`topp57_search.py`): heuristic random placement in a 10x10x10 grid
plus greedy choice among the (up to) six coordinate-order two-bend
routes per edge, conflict cost counting shared internal points and
routes through vertices; 40 placements x 60 routing restarts each.
Best conflict cost: K7 26, K6,6 57, circulant 6-regular on 14
vertices 76, circulant 6-regular on 20 vertices 177 — never zero,
even where drawings are known to exist (K7, K6,6), so the heuristic
is simply too weak; no construction and no counterexample found.
A first run's random-regular generator failed (pairing model) and
was replaced by circulant graphs, disclosed.

Proved Lean subcases, explicitly non-progress
(`OrthSubcases.lean`), under own explicit definitions (`Pt`,
`AxisSeg`, `Route1`, `Route2`, `dirs`, `IsUnitStep`):
* `route2_always`: any two grid points are joined by a route with
  at most two bends — disjointness, not bend budget, is the issue;
* `route1_iff`: one bend suffices exactly when the endpoints share
  a coordinate;
* `route0_iff`, `route1_of_axisSeg`, `route2_of_route1`: the bend
  hierarchy;
* `dirs_length`, `dirs_nodup`, `isUnitStep_mem_dirs`: exactly six
  axis directions, and every unit axis step is one of them;
* `degree_le_six`: incident edges with distinct first-step
  directions number at most 6 — degree 6 is the largest for which
  the question can be asked;
* `degree_six_uses_all`: a degree-6 vertex uses every direction
  exactly once;
* `main_subcase`: combined form.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs57.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms none for axisSeg_refl/symm,
route2_always, route1_iff, route0_iff, route1_of_axisSeg,
route2_of_route1, dirs_nodup, main_subcase; [propext, Quot.sound]
for isUnitStep_mem_dirs; [propext, Classical.choice, Quot.sound]
for degree_le_six/degree_six_uses_all.  Early runs had proof-script
errors only (wrong segment disjunct choices in route2_always and
route1_iff), fixed with no statement change; those runs' sorryAx
is not claimed.  `lake` was invoked by its elan path.

Non-duplicate by exact-ID/title GitHub search (see above),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 452 QUEUED behind 451.  Skip e-topp46-3d-orth-2bend
as a fresh attempt without a new degree-6 construction or
counterexample method.
