# oeis-a308416.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (`m % 4 = 3`,
prime `p`, `IsSquare (2 * p + m)`):
conclusion for `m ≤ 10000` by a 10001-entry
witness table in forty-one chunks of at most
250, kernel-checked, trial-division primality;
infinite family `m = s^2-6`, odd `s ≥ 3`,
via `p = 3`; necessary conditions.
Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
