# oeis-a350088.R1.H3 — subcases (explicitly non-progress)

Non-progress subcases of H3 (`c = 7` or `11`,
`n > 128`, `n % 16 ≠ 0`, non-square `n` represented
as `t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4`
with parity condition): conclusion for
`128 < n ≤ 5000`, both `c`, by a 9744-entry witness
table in thirty-nine chunks of at most 250,
kernel-checked; families `n = t ^ 2 + 7` and
`n = t ^ 2 + 11`; necessary bounds. Full H3
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
