# oeis-a377879.R1.H1 — subcases (explicitly non-progress)

For odd `m ≥ 3` not prime, `σ(m^2) ≠ 2*m^2-1` is proved when `m` has at
most two distinct prime factors (via `σ(m^2) * ∏ (p-1) < m^2 * ∏ p`), and
for odd `9 ≤ m ≤ 2001` by a 997-entry factorisation-certificate table,
kernel-checked in chunks of at most 250. Equality for odd `m ≥ 3` forces
at least three distinct prime factors. The full H1 is untouched.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound].
Crowding unverified; independently written; handoffs/reviews not read
or used. Desk dealing was unavailable (`main_index_unavailable`) during
this iteration, so no lease or desk notes were obtained (disclosed).
