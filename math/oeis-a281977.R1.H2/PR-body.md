# oeis-a281977.R1.H2 — non-progress subcases

Stated H2: every `n > 300` admits `x y z w`
with `x^2+y^2+z^2+w^2 = n`, `IsSquare x`, and
`IsSquare (-7x - 8y + 8z + 16w)` over `ℤ`.

Proved here, explicitly non-progress: the
conclusion for `300 < n ≤ 2300`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
Buchi, sigma-iterate, de Polignac, finite-graph
and finite-field candidates analysed/searched,
no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
