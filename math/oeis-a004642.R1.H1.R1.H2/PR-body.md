# oeis-a004642.R1.H1.R1.H2 — non-progress subcases

Stated H2: for `n > 15` with `n % 1458`
in the listed 16 residues,
`0 ∈ Nat.digits 3 (2 ^ n)`.

Proved here, explicitly non-progress:
the conclusion for `n ≤ 181520`, by a
2000-entry digit-position certificate
table (eight chunks of 250,
kernel-checked), plus criterion and
necessary conditions. Full H2 untouched.
Genuine attempt: eight scout batches;
sigma-primality, factorial-cube,
primitive-root and Sidon candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
