# oeis-a230494.R1.H1 — subcases (explicitly non-progress)

Non-progress subcases of H1 (`1 < y`, `b` prime,
`3 ≤ k`, `2*y^2-1 = b^k` implies `y = 78`):
conclusion for `y ≤ 5000` by a 4999-entry
cube-bound/`p^4` certificate table in twenty
chunks of at most 250, kernel-checked; instance
`y = 78`, `b = 23`, `k = 3`; necessary conditions
(`b` odd, `b^3 ≤ 2*y^2-1`). Full H1 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
