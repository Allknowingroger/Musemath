# oeis-a343387.R1.H2.R1.H1.R1.H2 — non-progress subcases

Stated H2: `m > 500150` gives `x y z`,
`0 < y`, `0 < z`,
`2x² + y²/4 + z⁴/16 = m`.

Proved, explicitly non-progress: conclusion
for `500150 < m ≤ 502150` (2000-entry
witness table, eight chunks of 250,
kernel-checked), even-witness criterion,
necessary bounds. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
