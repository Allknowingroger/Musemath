# OeisA303656.conjecture.R1.H2.R1.H3 — subcases (explicitly non-progress)

For every `500 < n ≤ 4500` with `n % 4 = 3`, witnesses
`c, d` with `9^c + 5^d ≤ n` and every prime factor
`q ≡ 3 [MOD 4]` of the remainder occurring to an even
power are proved by a 1000-entry witness/
factorisation-certificate table, kernel-checked; plus a
remainder-1 criterion and necessary conditions
(`9^c ≤ n`, `5^d ≤ n`). The full H3 is untouched.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound].
Crowding unverified; independently written; handoffs/reviews not read
or used.
