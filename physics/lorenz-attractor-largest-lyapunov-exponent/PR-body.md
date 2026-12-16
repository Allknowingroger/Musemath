Physics result: lorenz-attractor-largest-lyapunov-exponent

Certified enclosure [0, 34] for lambda_1, the largest Lyapunov
exponent of the SRB measure of the Lorenz attractor at the
classical parameters sigma=10, rho=28, beta=8/3. Explicitly
non-progress: progress means a certified enclosure of width at
most 0.1 (target 10^-3); this width is 34, and the lower end 0 is
as the brief allows.

Upper end by the crude bound the brief describes, proved in the
README: V = x^2+y^2+(z-38)^2 satisfies V'/2 <= -V + 5776/3, so the
attractor lies in V <= 5776/3, giving |y| < 44 and |38-z| < 44
(exact: 5776 < 3*44^2). Gershgorin row bounds for the symmetrised
Jacobian there are < max(34, 21, 58/3) = 34, so its largest
eigenvalue is < 34 throughout the trapping region and
lambda_1 <= 34. Far weaker than the numerical value 0.9056.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [0, 34] inside
the claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Prepared only — not submitted upstream.
