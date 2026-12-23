# oeis-a083339.R1.H1 — subcases (explicitly non-progress)

Stated H1: for `6 <= m` with `m % 4 = 0`,
primes `q r` with `q + r = m`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `6 <= m <= 4004`, `m % 4 = 0`
by a 1000-entry certificate table
(kernel-checked validity and coverage,
trial-division primality), plus criterion
and necessary conditions. Full H1 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
