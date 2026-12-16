Physics result: bell-polytope-three-binary-settings-four-outcome-facets

Certified enclosure [159, 50936507213646227557682273214960065107352853347634373824000]
for N, the number of classes of facets (positivity facets
included) of the (3,3,4,2) bipartite Bell local polytope under
relabelling of each party's settings and of the outcomes of
each setting separately. Explicitly non-progress: progress
would be determining N by a complete, checkable enumeration
(proving the 159 listed classes are all of them, or finding
missing classes); neither is claimed.

Lower end 159 cited from the brief, not proved here: Jesus and
Zambrini Cruzeiro list 159 classes (23,973,264 facets) and
write that the list may be complete but that they cannot prove
it. No listed class is re-enumerated or verified in this work.

Upper end C(512,39) is an own crude counting bound: the
polytope is the convex hull of the 512 deterministic
behaviours and has affine dimension exactly 39 (exact rational
rank computation in run.py). Every facet contains 39 affinely
independent deterministic vertices and is determined by any
such subset, so the number of facets, and hence N, is at most
C(512,39).

Own weaker check: the positivity inequality p(a,b|x,y) >= 0
defines a facet (exact rank 38 for its deterministic vertices,
verified in run.py), giving N >= 1 by own work alone.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside the
claim by exact rational comparison.

Independently written; handoff/review bodies not read or used,
no upstream code read or copied, no Builds-on. Desk metadata
for physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Disclosure: one initial checker invocation without
`--root` failed (path outside checkout); corrected
invocation OK, final checker verdict as above.

Prepared only — not submitted upstream.
