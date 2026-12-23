# oeis-a283273.R1.H2.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (`300 < n`,
`n % 8 = 2 ∨ n % 8 = 6`, `n = x^2+y^2+z^2` with
`x+2y+3z` a square or twice a square):
conclusion for `n ≤ 10000` by a 9700-entry
witness table in thirty-nine chunks of at most
250, kernel-checked; infinite family
`n = (u^2-5)^2+2`, `u ≥ 6`, `u % 8 = 5`;
necessary bounds. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
