# oeis-a227908.R1.H2 — non-progress subcases

Stated H2: for `n > 643` (and
`n ∉ {1, 16, 292}`), primes `p q` with
`p + q = 2 * n` and
`((p - 1) ^ 2 + q ^ 2).Prime`.

Proved here, explicitly non-progress:
the conclusion for `643 < n ≤ 2643`, by a
2000-entry Pratt/Lucas certificate table
(eight chunks of 250, kernel-checked),
plus criterion and necessary conditions.
Full H2 untouched.
Genuine attempt: eight scout batches;
palindrome-AP, Fibonacci-lcm,
nonsquare-`2^p+1` and repunit candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
