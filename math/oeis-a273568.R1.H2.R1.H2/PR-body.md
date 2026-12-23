# oeis-a273568.R1.H2.R1.H2 — non-progress subcases

Stated H2: for `n > 450`, integers `w x y z`
with `w^2+x^2+y^2+z^2 = n`, `0 ≤ x, y, z`, and
`w + x + 2y - 4z = 2m^3` for some natural `m`.

Proved here, explicitly non-progress: the
conclusion for `450 < n ≤ 2450`, by a 2000-entry
witness table (eight chunks of 250,
kernel-checked), plus criterion and necessary
bounds. Full H2 untouched.
Genuine attempt: eight scout batches;
pseudoprime-divisibility, prime-gap and
Erdos 11 finite-bound candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
