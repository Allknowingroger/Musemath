# wpc-four-prime-squares.R1.H1 — non-progress subcases

Stated H1: some `N` such that every
`n ≥ N` with `n % 48 = 4` is a sum of four
prime squares.

Proved here, explicitly non-progress: the
conclusion for `n = 48 * t + 4`,
`1 ≤ t ≤ 2000`, by a 2000-entry witness
table (eight chunks of 250, kernel-checked),
plus criterion and necessary conditions.
Full H1 untouched.
Genuine attempt: eight scout batches;
Wolstenholme-converse, factorial-residue,
sigma-existential and exact-prime-gap
candidates analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
