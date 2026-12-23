# oeis-a219966.R1.H2 — non-progress subcases

Stated H2: for `n > 1011`, primes
`p q` with `q + 6` prime,
`p + q + (n % 2) * q = n`, `2 * q ≤ n`.

Proved here, explicitly non-progress:
the conclusion for `1011 < n ≤ 3011`,
by a 2000-entry witness table (eight
chunks of 250, kernel-checked), plus
criterion and necessary conditions.
Full H2 untouched.
Genuine attempt: eight scout batches;
power-difference, base-3 digit,
Artin-Schreier and construction
candidates analysed/searched, no full
proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
