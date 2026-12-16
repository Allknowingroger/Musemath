Physics result: square-lattice-hard-core-uniqueness-threshold

Certified interval [1/3, 26753/5000] = [0.333..., 5.3506] for λ_u,
the uniqueness threshold of the hard-core lattice gas on ℤ².

Lower end 1/3 proved here by Dobrushin's uniqueness criterion: the
interdependence coefficients are c_{v,w} = λ/(1+λ) for neighbours
w of v (degree 4) and 0 otherwise, row sum 4λ/(1+λ) < 1 exactly
when λ < 1/3, so the Gibbs measure is unique for every λ < 1/3 and
λ_u ≥ 1/3. Upper end 26753/5000 = 5.3506 is the brief's explicitly
allowed cited bound (Blanca et al.), not proved here.

Explicitly non-progress: progress means a lower end above 2.538 or
an upper end below 5.3506; neither bar is approached. Desk metadata
carries no open-PR count, so crowding is unverified;
handoff/review bodies not read or used, no upstream code read or
copied, independently written.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside claim
(exact rational comparison).

Prepared only — not submitted upstream.
