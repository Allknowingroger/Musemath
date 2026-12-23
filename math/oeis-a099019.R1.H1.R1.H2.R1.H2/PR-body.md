# oeis-a099019.R1.H1.R1.H2.R1.H2 — non-progress subcases

Stated H2: every `k > 303`, `k % 4 = 0`,
admits primes `p q` with `p + q = k` or
`p - q = k`.

Proved here, explicitly non-progress: the
conclusion via sum for `303 < k ≤ 8300`,
`k % 4 = 0`, by a 2000-entry witness table
(eight chunks of 250, kernel-checked), plus
criterion and necessary bounds. Full H2
untouched.
Genuine attempt: eight scout batches;
totient-existential, 4-full sum, binomial
minFac and totient-product candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
