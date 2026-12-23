# oeis-a159802.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `m > 500`, a prime in
`[4m^2+1, (2m+1)^2-2m)`.

User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer.  Eight scout batches searched for a
genuinely tractable full, disproof or
structural target; Erdos396, mo-450685
(3x3 `a_i b_j + 1` squares), a ternary
quadratic form and a digit-sum problem
were analysed with no elementary full
proof found.  This fallback is therefore
honestly labelled non-progress, re-leased
explicitly by identifier.

Explicitly non-progress subcases:
conclusion for `500 < m ≤ 1500` by a
1000-entry Lucas certificate table (four
chunks of 250, kernel-checked validity
and coverage; prime factors of `p - 1`
`≤ 20000`), plus criteria and necessary
conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
