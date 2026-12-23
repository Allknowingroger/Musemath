# oeis-a214891.R1.H2.R3.H2 — non-progress subcases

Stated H2: for `m > 10000`, `m % 4 = 0`,
`m % 16 ≠ 0`, `m` outside a finite exception
set, naturals `a b c d` with
`m = a^2 + b^2 + c^4 + d^4`.

Proved here, explicitly non-progress: the
conclusion for `10000 < m ≤ 18000`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
factorial-square, Pell-type, Fermat-type and
sigma-xor candidates analysed/searched, no
full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
