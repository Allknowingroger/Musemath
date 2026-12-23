# oeis-a258139.R1.H1 — non-progress subcases

Stated H1: every `n > 0` admits `r ≤ 5` and
primes `p q` with `p ^ 2 + q = n + r`.

Proved here, explicitly non-progress: the
conclusion for `0 < n ≤ 2000`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H1 untouched.
Genuine attempt: eight scout batches;
sigma prime-power, Erdos11, four-squares,
sigma/totient and odd-perfect candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
