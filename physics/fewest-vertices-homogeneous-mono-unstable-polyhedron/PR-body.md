Physics result: fewest-vertices-homogeneous-mono-unstable-polyhedron

Certified enclosure [7, 18] for V_U, the fewest vertices of a
homogeneous mono-unstable convex polyhedron. Explicitly
non-progress: progress would be a lower end above 7 or an upper end
below 18; neither holds.

Both ends are the brief's known bounds, cited not proved here:
lower 7 (Bozoki, Domokos, Papp and Regos 2024); upper 18
(constructed 18-vertex, 18-face examples). Own weaker exact checks:
the identity (w-v).(v-G) = (|w-G|^2 - |v-G|^2 - |w-v|^2)/2, so every
vertex farthest from the centroid G is unstable (at least one
unstable equilibrium always; a tie for farthest gives two); the
regular tetrahedron has all 4 vertices unstable ((w-v).v = -4) and
the cube all 8 ((w-v).v = -2), so neither is mono-unstable. These
do not improve either cited end.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [7, 18] inside the
claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Prepared only — not submitted upstream.
