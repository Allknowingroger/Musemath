Physics result: couette-2d-global-stability-reynolds

Certified enclosure [0, 1/19] for kappa(L) = 1/Re_G(L) at
L = 1659/1000, reciprocal global-stability Reynolds number of 2D
plane Couette flow. Explicitly non-progress: progress would be an
upper end below 1/R_* with R_* approx 197.639, or a positive lower
end; neither holds (lower end 0, as the brief allows).

Upper end by the elementary energy method proved in the README:
dE/dt = -int u1 u2 - (1/Re)||grad u||^2 <= (1/2 - pi^2/Re)||u||^2
(AM-GM and Poincare in y, width 1, Dirichlet), so exponential
decay for Re < 2 pi^2, Re_G >= 2 pi^2 > 19 (exact rational check
pi > 31415/10000), kappa <= 1/19. This is the brief's explicitly
allowed elementary bound; whether kappa = 0 is untouched.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [0, 1/19] inside
the claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Prepared only — not submitted upstream.
