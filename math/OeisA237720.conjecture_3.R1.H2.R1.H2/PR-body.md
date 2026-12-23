# OeisA237720.conjecture_3.R1.H2.R1.H2 — non-progress subcases

Stated H2: for `n > 10002`, a prime `p < n`
with `(Nat.sqrt (n + p)).Prime`.

Proved here, explicitly non-progress: the
conclusion for `10002 < n ≤ 12002`, by a
2000-entry witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
`n^6+6^n`, Giuga-type, primitive-root prime,
Brocard rough step and almost-perfect
candidates analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
