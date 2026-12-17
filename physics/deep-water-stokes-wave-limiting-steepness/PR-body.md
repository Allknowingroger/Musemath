# Physics result: deep-water-stokes-wave-limiting-steepness

Certified interval for s_ext = H/lambda, steepness of the extreme
(120-degree crest) Stokes wave on deep water: [0, 29/100].

Explicitly non-progress: width 0.29 versus the brief's 1e-8
target; no digit certified, numerical value not used. Lower end
0 trivial (H >= 0, lambda > 0). Upper end: Plotnikov-Toland
proved the extreme wave's surface inclination |theta| decreases
monotonically from crest to trough with sup |theta| = 30 degrees,
so |eta'| <= tan(30 degrees) = 1/sqrt(3) a.e.; crest-to-trough
horizontal distance is lambda/2 by symmetry, hence
H <= lambda/(2 sqrt(3)) and s_ext <= 1/(2 sqrt(3)) < 29/100 by
exact rational check 1/12 < (29/100)^2 (10000 < 10092) in run.py.
The Plotnikov-Toland theorem is cited, not reproved; the
integration and rounding are this evidence's contribution. The
brief requires both ends proved and offers no elementary bound,
so read the upper end as conditional on that published theorem.

Checker: physics_evidence_check.py OK (exit 0);
physics_run.sh (unshare sandbox) run exit 0, certified
interval [0, 29/100] inside claim by exact rational comparison.

Route: full catalogue re-scouted (68 problems; 56 done in
iterations 1-56; of the 12 remaining, 8 returned
reported_solved_elsewhere and were not leased, and 3 certified
count problems have no known finite upper bound). Crowding
unverified (physics desk metadata carries no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or
used; no upstream code read or copied; no Builds-on.
Independent work. Nothing submitted upstream in this loop;
Musemath snapshot only.

Disclosure: full catalogue re-scouted (68 problems, 56 done); 8
remaining returned reported_solved_elsewhere and were not leased,
and 3 certified count problems have no known finite upper bound,
so Stokes steepness was the only remaining finite quantity.

Prepared only — not submitted upstream.
