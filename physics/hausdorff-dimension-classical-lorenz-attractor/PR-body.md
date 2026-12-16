Physics result: hausdorff-dimension-classical-lorenz-attractor

Certified enclosure [2, 12007/5000] = [2, 2.4014] for
d = dim_H Lambda, the Hausdorff dimension of the classical
Lorenz attractor (sigma=10, rho=28, beta=8/3). Explicitly
non-progress: this is exactly the brief's known bound
2 <= d <= 2.4014. Lower end 2 cited from the brief (d > 2, no
explicit margin); upper end is Leonov's Lyapunov-dimension
bound 3 - (82/3)/(11+sqrt(1201)) = 2.40131..., cited not proved
here, verified <= 12007/5000 by exact rational arithmetic in
run.py (and > 2.4013, so no progress by rounding). Progress
would be an explicit lower bound 2+eps or an upper bound below
2.4013; neither is claimed.

Own weaker checks in the README: 1 <= d <= 3 (Lambda subset of
R^3; Lambda contains the unstable manifold of the origin, a
nonconstant smooth curve since the Jacobian there has a positive
eigenvalue (-11+sqrt(1201))/2, discriminant 1201 > 121 exact).

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [2, 12007/5000]
inside the claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Disclosure: Stokes steepness was leased first in this
iteration, then released unused before any work (no
elementary bound offered, no honest tractable enclosure);
the standard map returned reported_solved_elsewhere at
scout and was not leased.

Prepared only — not submitted upstream.
