# oeis-a104246.R1.H2 — non-progress subcases

Stated H2: for `n > 300`, `n` is a sum of
five tetrahedral numbers.

Proved here, explicitly non-progress:
the conclusion for `300 < n ≤ 2300`, by a
2000-entry witness table (eight chunks of
250, kernel-checked), plus criterion and
necessary conditions. Full H2 untouched.
Genuine attempt: eight scout batches;
Proth-type primality, magic-square-of-
squares, Pell-type and Mersenne/Wagstaff
candidates analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
