# oeis-a160325.R1.H2.R1.H2 — non-progress subcases

Stated H2: `n > 350` gives `t j k` with
`t(t+1)/2 + (2j)² + k(3k-1)/2 = n`.

Proved, explicitly non-progress: conclusion
for `350 < n ≤ 2350` (2000-entry witness
table, eight chunks of 250, kernel-checked),
exact criterion, necessary bounds. Full H2
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
