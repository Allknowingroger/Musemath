# oeis-a191363.R1.H1 — subcases (explicitly non-progress)

Stated H1: odd non-prime-power `u > 1` has
`sigma 1 u + 2 != 2 * u`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `u <= 5000` by a 2500-entry
factorisation-certificate table (ten chunks
of 250, kernel-checked validity and
coverage), plus semiprime criterion,
necessary conditions and sharpness at
`u = 3`. Full H1 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
