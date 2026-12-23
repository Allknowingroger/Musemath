# oeis-a182481.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `1000 < n`, some `k > 0` with
`6 * k * n - 1` and `6 * k * n + 1` prime.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `1000 < n <= 3000` by a
2000-entry certificate table
(kernel-checked validity and coverage,
Pratt/Lucas primality), plus criterion
and necessary conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
