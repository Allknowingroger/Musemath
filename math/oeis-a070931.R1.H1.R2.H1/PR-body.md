# oeis-a070931.R1.H1.R2.H1 — non-progress subcases

Stated H1: every even `u ≥ 5` whose `u ^ 3 + 1`
prime divisors are `2` or `1 % 4` (and divide
`u + 1` or are `1 % 12`) has
`z ^ 2 ≠ u ^ 5 + u ^ 3 + 1` for all `z`.

Proved here, explicitly non-progress: necessary
conditions (`u % 4 = 0`; any solution has
`u % 3 ≠ 2`, `z` odd, `Nat.Coprime z u`,
`z ^ 2 + u ^ 2 = (u ^ 2 + 1) * (u ^ 3 + 1)`), and
the conclusion for even `6 ≤ u ≤ 2000` by a
998-entry kernel-checked square-bracket table.
Full H1 untouched.
Genuine attempt: eight scout batches;
prime-counting, factorial, functional-equation,
eighth-power, ternary-form and this target's
Gaussian-descent candidates analysed/searched,
no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
