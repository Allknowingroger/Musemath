# oeis-a100570.R1.H1 — non-progress subcases

Stated H1: for even `n ≥ 1024` with no
representation `n = k^2 + 2*q`, `q` prime,
there exist `k p q`, `p q` prime, with
`n = k^2 + p*q`.

Proved here, explicitly non-progress: the
conclusion for even `1024 ≤ n ≤ 5022` by a
2,000-entry witness table kernel-checked in
eight chunks of 250, a criterion, and
necessary bounds. Full H1 untouched.
Genuine attempt: eight scout batches;
union-closed min-size-3, factorial-modulus,
sigma-of-square, coprime-orders and
triperfect candidates analysed/searched, no
full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
