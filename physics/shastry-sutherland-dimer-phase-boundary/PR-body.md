Physics result: shastry-sutherland-dimer-phase-boundary

Certified enclosure [1/2, 1] for g_d = sup{g >= 0 : e_0(g) = -3/8},
the end of the dimer-singlet phase of the spin-1/2
Shastry-Sutherland model (dimer coupling 1, square-bond coupling g).
Explicitly non-progress: progress means a lower end above 0.63 or an
upper end below 0.7050 (published rigorous bounds 0.5914 and
0.7050); neither holds.

Both ends are the brief's explicitly allowed cited ends: lower 1/2
(Shastry-Sutherland 1981), cited not proved here; upper 1 from the
Neel product state energy 1/8 - g/2 per site, below -3/8 for g > 1,
arithmetic checked exactly in run.py. Own weaker exact checks:
singlet dimer bond energy -3/4 (-3/8 per site), and a finite
two-dimer cluster whose singlet product is an exact eigenvector with
eigenvalue -3/2 for every g (cross term annihilates it, exact
rational 16x16 matrices) -- the local cancellation behind the dimer
product being an exact eigenstate, not a ground-state proof for any
g > 0.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside the claim
by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Prepared only — not submitted upstream.
