# oeis-a220419.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `557 < n`, positive `x y` with
`x + y = n` and `2*x+1`, `2*y-1`, `x^3+2*y^3`
all prime.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `557 < n <= 2557` by a
2000-entry Pratt/Lucas-certificate table
(eight chunks of 250, kernel-checked validity
and coverage), plus criterion and necessary
conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
