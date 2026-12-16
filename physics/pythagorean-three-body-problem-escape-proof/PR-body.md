# Physics result: pythagorean-three-body-problem-escape-proof

Certified interval for χ ∈ {0, 1}, the escape indicator of
Burrau's Pythagorean three-body orbit: [0, 1].

Explicitly non-progress: this is exactly the brief's known
interval, and both ends hold by the definition χ ∈ {0, 1}.
The escape is neither proved nor disproved; no validated
integration was performed. Own exact rational checks of the
initial data only: centre of mass at the origin, angular
momentum 0, pairwise distances 5, 4, 3, energy −769/60,
moment of inertia 60 with I″(0) = −769/30 (Lagrange–Jacobi),
so the configuration initially contracts.

Checker: physics_evidence_check.py OK (exit 0);
physics_run.sh (unshare sandbox) run exit 0, certified
interval inside claim by exact rational comparison. (One
initial run refused because run.py printed endpoints as
numbers, not strings; corrected, final verdict above.)

Crowding unverified (physics desk metadata carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies not
read or used; no upstream code read or copied; no Builds-on.
Independent work. Nothing submitted upstream in this loop;
Musemath snapshot only (parent posts entry 172).

Prepared only — not submitted upstream.
