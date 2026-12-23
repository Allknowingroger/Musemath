# oeis-a234504.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `140 < n`, positive `k m` and `e`
with `k + m = n`,
`4 * Nat.totient k + Nat.totient m = 4 * e` and
`(2 ^ e - 5).Prime`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `140 < n <= 340` by a 200-entry
certificate table (kernel-checked validity and
coverage, totient factorisation certificates,
Pratt/Lucas primality for `2 ^ e - 5`, `e <= 66`),
plus criterion and necessary condition.
Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
