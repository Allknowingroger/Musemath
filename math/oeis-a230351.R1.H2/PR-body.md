# oeis-a230351.R1.H2 — non-progress subcases

Stated H2: for `n > 750`, primes splitting
`n = p + q` with `p`, `2 * p ^ 2 - 1` and
`2 * q ^ 2 - 1` prime.

Proved here, explicitly non-progress: the
conclusion for `750 < n ≤ 2750`, by a 2000-entry
Pratt/Lucas certificate table (eight chunks of
250, kernel-checked), plus criterion and
necessary conditions. Full H2 untouched.
Genuine attempt: eight scout batches; Euclid
squarefree, `2^k mod k`, binomial-cover,
totient-duplicate, divisor-difference, Erdos 11
and almost-perfect candidates analysed/searched,
no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
