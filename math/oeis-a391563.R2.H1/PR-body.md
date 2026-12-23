# oeis-a391563.R2.H1 — non-progress subcases

Stated H1: for even `n ≥ 12`, primes
`p r` exist with `p + reverse10(r) = n`.

Proved here, explicitly non-progress:
the conclusion for even `12 ≤ n ≤ 4010`,
by a 2000-entry witness table (eight
chunks of 250, kernel-checked), plus
criterion and necessary conditions.
Full H1 untouched.
Genuine attempt: eight scout batches;
Fermat-factor, abundancy-doubling,
Zeckendorf and cubes candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
