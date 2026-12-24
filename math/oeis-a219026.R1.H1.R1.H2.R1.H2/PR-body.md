# oeis-a219026.R1.H1.R1.H2.R1.H2 — subcases (explicitly non-progress)

For odd `1150 < n ≤ 3149`, a prime `p ≤ n` with `2n - p` and
`2n + p - 2` both prime is proved by a 1000-entry witness table,
kernel-checked; plus a `p = 3` criterion and necessary conditions
(`p` odd, `2 ≤ p`). The full H2 is untouched.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound].
Crowding unverified; independently written; handoffs/reviews not read
or used.
