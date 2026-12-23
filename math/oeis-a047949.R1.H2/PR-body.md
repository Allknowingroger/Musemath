# oeis-a047949.R1.H2 — non-progress subcases

Stated H2: for `2 ≤ n`, `1001 < n`, some
`m ≤ n` with `n - m` and `n + m` prime.

Proved here, explicitly non-progress:
the conclusion for `1001 < n ≤ 3001`, by
a 2000-entry witness table (eight chunks
of 250, kernel-checked), plus criterion
and necessary conditions. Full H2
untouched. Genuine attempt: eight scout
batches; polynomial-cubes, Wilson-type,
base-3 digit and cusp-form candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
