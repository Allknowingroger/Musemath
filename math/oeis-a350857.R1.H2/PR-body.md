# oeis-a350857.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (odd `n ≠ 95, 255`,
not a sum of two squares, represented as
`2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2` with
`IsSquare w ∨ IsSquare x`): conclusion for odd
`n ≤ 10000` by a 10000-entry witness table in
forty chunks of 250, kernel-checked; family
`n = t ^ 2 + 3`; necessary bounds. Full H2
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
