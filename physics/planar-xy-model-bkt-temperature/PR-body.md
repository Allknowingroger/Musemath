Physics result: planar-xy-model-bkt-temperature

Certified interval [0, 5673/5000] = [0, 1.1346] for T_c, the
Berezinskii–Kosterlitz–Thouless temperature of the square-lattice XY
model.

Both ends are the brief's explicitly allowed cited ends: lower end 0
(Frohlich–Spencer 0 < beta_c < infinity, so T_c > 0) and upper end
1.1346 (Aizenman–Simon comparison), cited not proved here. The README
also proves a far weaker own bound T_c <= 8 via the Dobrushin
uniqueness criterion at beta = 1/8 (interdependence coefficients
<= tanh(1/4) < 1/4, row sum < 1, hence exponential decay of
correlations at beta = 1/8 and beta_c >= 1/8).

Explicitly non-progress: progress means a positive lower end or an
upper end below 1/ln(1+sqrt(2)) ~= 1.13459; neither holds. Desk
metadata carries no open-PR count, so crowding is unverified;
handoff/review bodies not read or used, no upstream code read or
copied, independently written.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside claim
(exact rational comparison).

Prepared only — not submitted upstream.
