# oeis-a306790.R1.H2 — non-progress subcases

Stated H2: every `n > 300` is
`x * (3 * x + 1) / 2 + y * (y + 1) * (y + 2) / 2
  + z * (z + 1) * (z + 2) / 6`
for some nonzero integer `x` and naturals
`y z` (integer divisions, all exact).

Proved here, explicitly non-progress: the
conclusion for `300 < n ≤ 2300`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
Hardy–Littlewood, Cerny-potential,
divisor-count and zero-digit candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
