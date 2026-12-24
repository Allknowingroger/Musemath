# oeis-a218797.R1.H2.R1.H2 — non-progress subcases

Stated H2: every `n` with `1715 ≤ n` and
`1978 < n` admits primes `p ≤ q ≤ r` with
`p + q + r + 1 = 2 * n` and
`p ^ 2 + q ^ 2 + r ^ 2` prime.

Proved here, explicitly non-progress: the
conclusion for `1978 < n ≤ 3978`, by a
2000-entry Pratt/Lucas certificate table
(eight chunks of 250, kernel-checked), plus
criterion and necessary conditions. Full H2
untouched.
Genuine attempt: eight scout batches; prime
constellation, prime-closure, sigma equation,
Mersenne, Fibonacci-binary and quaternary-form
candidates analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
