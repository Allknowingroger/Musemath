# oeis-a245203.R1.H2.R1.H2 — non-progress subcases

Stated H2: for `n > 1150`, some `k ≤ n` with
`4 * (n - k) + 3` and `4 * (n + k) + 3` prime.

Proved here, explicitly non-progress: the
conclusion for `1150 < n ≤ 3150`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
conditions. Full H2 untouched.
Genuine attempt: eight scout batches;
digit-product, Mersenne-exponent,
Giuga/Carmichael-type and Beal-step candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
