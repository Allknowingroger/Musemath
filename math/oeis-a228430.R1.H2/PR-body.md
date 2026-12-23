# oeis-a228430.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `300 < n`, some `x y > 0`
with `x + y = n` and
`x ^ 4 + y * (y + 1) / 2` prime, and
likewise with `x ^ 3`.

User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer. This candidate was released and
eight scout batches searched for a
genuinely tractable full, disproof or
structural target; the structural
candidate oeis-a105402.R1.H2.R2.H1 was
held and analysed with no elementary
full proof found, and disproof searches
on other candidates found no
counterexample. This is therefore an
honestly labelled non-progress fallback,
re-leased explicitly by identifier.

Explicitly non-progress subcases: both
conjuncts for `300 < n ≤ 2300` by a
2000-entry certificate table (eight
chunks of 250, kernel-checked validity
and coverage; separate Lucas-certificate
witnesses, prime factors of `v - 1`
`≤ 20000`), plus criterion and necessary
bounds. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
