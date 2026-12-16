Physics result: regular-tetrahedra-packing-density-upper-bound

Certified enclosure [4000/4671, 1] for phi_T, supremum of upper
densities of packings of R^3 by congruent regular tetrahedra.
Explicitly non-progress: progress means an upper end substantially
below 1 (e.g. <= 0.99) or a lower end above 4000/4671; neither
holds, and the brief's best proved upper bound 1 - 2.6e-25 is far
stronger than 1.

Lower end is the brief's explicitly allowed cited end
(Chen, Engel and Glotzer 2010), cited not proved here. Upper end 1
is trivial from disjoint interiors. Own weaker enclosure [1/3, 1]
proved in the evidence README: regular tetrahedron with vertices
(0,0,0), (1,1,0), (1,0,1), (0,1,1) (all squared edge lengths 2),
volume |det|/6 = 1/3, inside the unit cube; Z^3 translates pack at
density 1/3. run.py checks the exact arithmetic and prints the
interval.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside the claim
by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 1 at lease).

Prepared only — not submitted upstream.
