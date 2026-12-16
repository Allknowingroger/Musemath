Physics result: classical-henon-map-attracting-periodic-orbit

Certified enclosure [0, 1/29] for theta = 1/p*, where p* is the
least period of an attracting periodic orbit of the classical
Henon map H(x,y) = (1 + y - (7/5)x^2, (3/10)x) in Henon's
quadrilateral Q (theta = 0 if none). Explicitly non-progress:
this is exactly the brief's known bound. Lower end 0 by
definition; upper end 1/29 is the brief's cited bound (Galias and
Tucker 2015: no sink of period <= 28), cited not proved here.
Progress would be a positive lower end or an upper end 1/(N+1)
with N >= 29; neither is claimed.

Own weaker exact check in the README: no period-1 sink anywhere.
Fixed points satisfy (7/5)x^2 + (7/10)x - 1 = 0, so
x = (-7/10 +- sqrt(609/100))/(14/5) and both have |x| > 62/100
(exact: (246/100)^2 < 609/100). DH has trace -(14/5)x and
determinant -3/10; Jury requires |trace| < 7/10, i.e. |x| < 1/4,
for a sink. Contradiction. Only period 1 excluded.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [0, 1/29] inside
the claim by exact rational comparison.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).

Disclosure: the PLAN desk note initially had the
fixed-point equation's linear-term sign wrong; corrected by
a later desk note, conclusion unchanged, evidence files
correct.

Prepared only — not submitted upstream.
