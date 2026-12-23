# oeis-a022552.R1.H2 — non-progress subcases

Stated H2: for `500 < n`, some `x y z`
with `n = x ^ 2 + y ^ 2 + z ^ 3` or
`n = x ^ 2 + y ^ 2 + z ^ 3 + 2`.

Proved here, explicitly non-progress:
the conclusion for `500 < n ≤ 2500`, by
a 2000-entry witness table (eight chunks
of 250, kernel-checked), plus criterion
and necessary bounds. Full H2
untouched. Genuine attempt: eight scout
batches; Giuga-sum, zero-digit,
prime-step, union-closed, mex-array and
Sidon candidates analysed/searched, no
full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
