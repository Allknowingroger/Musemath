# oeis-a228431.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `764 < n`, positive `x y` with
`n = x + y` and
`x * (x + 1) / 2 + y * (2 * y - 1)` prime.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `764 < n <= 2764` by a
2000-entry Pratt/Lucas-certificate table
(eight chunks of 250, kernel-checked validity
and coverage), plus criterion and necessary
conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
