# oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2 — non-progress subcases

Stated H2: every `n > 9150` admits `k` with
`n - k` and `n + k` both prime.

Proved here, explicitly non-progress: the
conclusion for `9150 < n ≤ 11150`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
smooth-square, psi-implication, prime-list,
recurrence, prime-set, inverse-interval and
sigma-Mersenne candidates analysed/searched,
no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
