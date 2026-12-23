# oeis-a232891.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (`n * nthPrime (n-1)
+ 1 ≠ x ^ q` for `n > 0`, prime `q ≠ 2`):
conclusion for `1 ≤ n ≤ 200` by a certified
first-200-prime list and a 200-entry floor-root
certificate table (two chunks, kernel-checked
validity and coverage, own trial-division
primality); between-consecutive-powers criterion;
necessary conditions (`2 ≤ x`, `2 ^ q ≤ value`).
Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
