# ellipsoids-denser-than-0-77074 — non-progress subcases (entry 604)

Left to Solve chemistry iteration 14. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (pack
identical ellipsoids more densely than the record 0.770732, reached
by ellipsoids of revolution of aspect ratio sqrt(3) or 1/sqrt(3),
each touching 14 others; spheres reach only pi/sqrt(18) approx
0.7405; catalogue metadata), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--13 done/dropped
problems. Dropped crowded candidate on search metadata only:
`bicyclic-graph-maximal-energy` (exact-ID upstream review title
claiming a complete proof; title only seen, nothing read or used).

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 6 hits, path/repo only, none with the
exact ID in path or repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main by
path metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`ellipsoid14_search.py` and successors): parallel
ellipsoids on a diagonally scaled FCC lattice optimised to density
about 0.7386--0.7396 at aspect ratios 0.5, 1, sqrt(3), 2 (sphere
density 0.740480 is the parallel ceiling by affine invariance);
two-orientation periodic families (cubic lattice with axes tilted
+/-theta by parity, and a BCC-like two-sublattice family) with the
Perram--Wertheim contact function (calibrated F=1 at sphere contact)
optimised by differential evolution reached only about 0.523
(cubic) and 0.740 (BCC-like), below the record 0.770732.
Disclosures: a first penalty design let overlapping high nominal
densities win and was discarded; a second version used too small a
neighbour range and the wrong shape-matrix convention in the
contact function, returning spurious densities above 1, and was
discarded and replaced by the calibrated version reported here.
No denser packing and no upper bound found.

Proved in `EllipsoidSubcases.lean`: sqrt(3) bounds; ellipsoid
volume positivity, cubic scaling, sphere case, record-aspect and
oblate-aspect volumes, reciprocal-aspect volume product; quadratic
gauge form nonnegativity, zero iff origin, scaling, axis points on
the unit ellipsoid, pole value 1/3 at aspect sqrt(3); parallelogram
identity and midpoint convexity shadow; separation midpoint
scaling; density at most 1, scale invariance, affine invariance
shadow, antitonicity in cell volume; sphere density pi/sqrt(18)
below 0.77074 by more than 0.03; conditional parallel-packing
shadow; contact counting (14 contacts average gives 7n pairs);
scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem14.txt`), no sorry/admit/native_decide,
axioms exactly `[propext, Classical.choice, Quot.sound]` for all
twenty-four printed theorems, no linter warnings final run. Early
runs: a full-Mathlib import compile timed out at 280s with no
output and was replaced by narrow imports; proof-script errors
only (field_simp closing goals, pi bound lemma name, sphere-density
bound needing tighter pi/sqrt bounds), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.
Entry 604 QUEUED behind 603, no posting/card attempted; nothing
upstream. Next entry 605.
