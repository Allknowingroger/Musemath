# oeis-a338103.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (positive `n`,
`n % 8 ≠ 0, 2`, no four-square representation
with `x + 2y + 3z = 4^k` implies `n ≤ 4627`):
every such-residue `4628 ≤ n ≤ 10000` has a
representation, by a 5373-entry witness table
in twenty-two chunks of at most 250,
kernel-checked; family `n = w ^ 2 + 256`;
necessary conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
