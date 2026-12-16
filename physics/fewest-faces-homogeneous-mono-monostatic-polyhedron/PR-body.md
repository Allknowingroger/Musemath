Physics result: fewest-faces-homogeneous-mono-monostatic-polyhedron

Certified enclosure [6, 56946] for F*, the least number of faces
of a nondegenerate homogeneous mono-monostatic convex polyhedron
(exactly one stable face, exactly one unstable vertex, centroid
of the uniform solid). Explicitly non-progress: this is exactly
the brief's known bound 6 <= F* <= 56946. Both ends cited from
the brief, not proved here: lower 6 (Conway-Guy tetrahedron;
single unstable vertex forces >= 7 vertices, arXiv:2401.17906),
upper 56946 (smaller explicit exactly-verified example,
arXiv:2609.07827). Progress would be a lower end above 6 or an
upper end below 56946 (below 1000 answers the yes/no question);
neither is claimed.

Own weaker exact checks in the README/run.py: regular tetrahedron
has S = 4 stable faces and U = 4 unstable vertices, cube has
S = 6, U = 8, so neither is mono-monostatic; Poincare-Hopf
S - H + U = 2 with S = U = 1 forces H = 0.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [6, 56946]
inside the claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Disclosure: one initial checker invocation with the wrong
argument form was refused; corrected to directory form,
final checker verdict as above.

Prepared only — not submitted upstream.
