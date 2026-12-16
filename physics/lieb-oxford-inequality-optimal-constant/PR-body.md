Physics result: lieb-oxford-inequality-optimal-constant

Certified interval [767/1000, 79/50] = [0.767, 1.58] for C_LO, the
optimal constant in the Lieb-Oxford inequality.

Lower end 767/1000 proved here by an explicit trial measure: N = 2,
P the product of two uniform distributions on the unit ball, giving
E_ind(P) = -6/5 exactly and int rho^(4/3) = 2(3/(2π))^(1/3), so
C_LO ≥ (3/5)(2π/3)^(1/3) > 767/1000 by an exact rational comparison
using π > 31415/10000. Upper end 79/50 = 1.58 is the brief's known
refereed bound (Lewin–Lieb–Seiringer 2022), cited not proved here.

Explicitly non-progress: progress means a lower end above 1.4442 or
an upper end below 1.5338543774; neither bar is approached. Desk
metadata carries no open-PR count, so crowding is unverified;
handoff/review bodies not read or used, no upstream code read or
copied, independently written.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside claim
(exact rational comparison).

Prepared only — not submitted upstream.
