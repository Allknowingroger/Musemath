# oeis-a046927.R1.H1.R1.H2 — non-progress subcases

Stated H2: for odd `n > 5000`, primes
`p q` with `n = p + 2 * q`.

Proved here, explicitly non-progress:
the conclusion for odd `5000 < n ≤ 8999`,
by a 2000-entry witness table (eight
chunks of 250, kernel-checked), plus
criterion and necessary conditions. Full
H2 untouched. Genuine attempt: eight scout
batches; fractional-part inequality,
sigma-sigma existential, even abundancy
and bounded-squares candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
