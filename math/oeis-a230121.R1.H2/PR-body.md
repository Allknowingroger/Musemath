# oeis-a230121.R1.H2 — non-progress subcases

Stated H2: for `n % 5 = 2`, `12 < n`,
there are `0 < x ≤ y ≤ z`, `x + y + z = n`
with
`x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2`.

Proved here, explicitly non-progress:
the conclusion for `n = 5*m + 2`,
`3 ≤ m ≤ 402` (`n ≤ 2012`), by a
400-entry kernel-checked witness table
(chunks 250 + 150), plus a division-free
criterion and necessary bounds. Full H2
untouched. Genuine attempt: eight scout
batches; digit-valuation, divisor-interval
and prime-divisor candidates analysed,
no full proof; no linear family for this
residue class (denominators ≤ 100
searched).

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
