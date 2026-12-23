# OeisA233544.conjecture_3.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: odd `n > 401`, some
`k = r ^ 2 ∨ k = 2 * r ^ 2`, `k + 2 < n`,
with `σ 1 k + (n - k).totient ^ 2` prime
whenever `> 2` and odd.

Explicitly non-progress subcases:
conclusion for odd `401 < n ≤ 5401` by a
2500-entry certificate table (ten chunks
of 250, kernel-checked validity and
coverage; factorisations for sigma/totient
product formulas, Lucas primality), plus
criterion and necessary bounds. Full H2
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
