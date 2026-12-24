# oeis-a002620.R2.H2.R1.H1 — non-progress subcases

Stated H1: for `2092 ≤ m`, a prime strictly
between `m^2` and `(m+1)^2`.

Proved here, explicitly non-progress: the
conclusion for `2092 ≤ m ≤ 4091` by a
2,000-entry Pratt/Lucas certificate table
kernel-checked in eight chunks of 250, a
criterion, and necessary bounds. Full H1
untouched.
Genuine attempt: eight scout batches;
prime-gap cube, finite twin-like set, Erdos699
binomial gcd and `n^k-k` candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
