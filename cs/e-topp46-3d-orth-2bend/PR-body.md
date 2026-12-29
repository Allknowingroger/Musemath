# CS result: e-topp46-3d-orth-2bend (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (two-bend
3D orthogonal drawings for maximum degree 6; untouched — known
true for degree at most 5, three bends always).
Proved: any two grid points are joined by a route with at most two
bends; one bend suffices exactly when the endpoints share a
coordinate; exactly six axis directions, every unit axis step is
one of them; incident edges with distinct first-step directions
number at most 6, and a degree-6 vertex uses every direction
exactly once.
Search (double thinking time): heuristic placement plus greedy
two-bend routing never reached zero conflicts for K7, K6,6 or
circulant 6-regular graphs on 14/20 vertices (best costs
26/57/76/177), even where drawings are known; no construction or
counterexample found.
GitHub search (all of GitHub, exact ID/title, metadata only): 0
PRs/issues, 0 repositories; code hits are the upstream statement
and reduction paths plus catalogue mirrors, no proofs/ path —
non-duplicate, not crowded by exact search.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide, axioms
none for most printed theorems, [propext, Quot.sound] for
isUnitStep_mem_dirs, [propext, Classical.choice, Quot.sound] for
the degree bounds.
othersWorking 0 at lease, independently written, handoffs not read
or used.  Nothing submitted upstream (no fork); Musemath entry 452
QUEUED behind 451.
