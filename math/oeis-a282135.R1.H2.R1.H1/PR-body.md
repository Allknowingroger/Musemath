# oeis-a282135.R1.H2.R1.H1 — non-progress subcases

Stated H1: every `k ≥ 2` admits `a b` with
`6 * a + 1` and `6 * b + 5` prime and
`a + b + 1 = k`.

Proved here, explicitly non-progress: the
conclusion for `2 ≤ k ≤ 2001`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H1 untouched.
Genuine attempt: eight scout batches;
radical-bound, Egyptian-fraction, square-
condition, recurrence, product-equation and
prime-step candidates analysed/searched, no
full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
