# Oppermann.oppermann_conjecture.R1.H2.R1.H2 — non-progress subcases

Stated H2: for `1000 ≤ m`, a prime
`m * (m + 1) + d` with `1 ≤ d ≤ m`,
`d % 2 = 1`, and a prime `(m + 1) ^ 2 + d`
with `1 ≤ d ≤ m`, `(m + d) % 2 = 0`.

Proved here, explicitly non-progress:
the conclusion for `1000 ≤ m ≤ 1999`, by
a 1000-entry Lucas-certificate table
(four chunks of 250, kernel-checked),
plus criteria and necessary conditions.
Full H2 untouched. Genuine attempt:
eight scout batches; central-binomial
residue, Euler-pseudoprime, covering-set,
repunit and digit-product candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
