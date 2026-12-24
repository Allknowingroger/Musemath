# oeis-a072296.R1.H2 — subcases (explicitly non-progress)

For every `5 ≤ q ≤ 2004`, distinct primes `r, s` with `r + s = 2q`
are proved by a 2000-entry witness table, kernel-checked; plus an
`r = 3` criterion and necessary conditions (both witnesses odd).
The full H2 is untouched.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound].
Crowding unverified; independently written; handoffs/reviews not read
or used.
