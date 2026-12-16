Physics result: henon-map-topological-entropy

Certified enclosure [46469/100000, 1733/2500] = [0.46469, 0.6932]
for h = h_top(H|_K), the topological entropy of the Henon map
H(x,y) = (1 + y - (7/5)x^2, (3/10)x) on its set K of bounded
orbits. Explicitly non-progress: progress means a lower bound
above 0.46469 or an upper bound below log 2; neither holds.

Both ends are the brief's explicitly allowed cited ends (lower
0.46469, Newhouse et al. 2008; upper 0.6932, log 2 rounded up),
cited not proved here. Own weaker bound proved in the evidence
README: h <= 2 ln(21/5), via K contained in
[-10/7, 10/7] x [-3/7, 3/7] (orbit recurrence gives
(7M-10)(2M+1) <= 0 for M = sup|x_n|), H (21/5)-Lipschitz there
(Frobenius norm of DH squared <= 1709/100 < (21/5)^2), and a
grid/separated-set counting argument. run.py checks the exact
rational arithmetic and prints the interval.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside the claim
by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Prepared only — not submitted upstream.
