# Erdos307.erdos_307.R2.H1.R1.H1 — FULL proof

Stated H1: coprime `a b`, `0 < b ≤ a`,
`1 < l`, `a² + b² < l(ab)`,
`bc + ad = a² + b²`, and
`(l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c)`
imply `c = b`.

Proved in full elementarily: `c < b` forces
`a = b = 1`, `c = 0` by coprimality,
contradicting `l > 1`; otherwise
`c = b + at`, `d + bt = a`, size gives
`t < l` for `t > 0` while divisibility and
coprimality give `l ∣ t`.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
