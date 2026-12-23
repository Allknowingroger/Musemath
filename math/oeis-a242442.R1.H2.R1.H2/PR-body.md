# oeis-a242442.R1.H2.R1.H2 — non-progress subcases

Stated H2: every even `n > 2000` admits odd
`u v` and integer `w ≥ -1`, `w % 6 = 5`, with
`24 * n + 4 = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2`.

Proved here, explicitly non-progress: the
conclusion for even `2000 < n ≤ 6000`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
exponential-sum, cubic/Pell, pronic-product,
floor-iteration and sigma-equation candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
