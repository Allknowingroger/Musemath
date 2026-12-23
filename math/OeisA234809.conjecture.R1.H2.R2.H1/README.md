# OeisA234809.conjecture.R1.H2.R2.H1 — subcases (explicitly non-progress)

Stated H1: for even `n` with `4000 < n`, there
exists `m > 0` with `m ^ 2 / 2 ≤ n`,
`n - (2 * m - 1)` prime and `4 * m - 1` prime.
Bounded audit found no elementary full proof
(prime-pair type). This entry proves honestly
non-progress subcases:

* the conclusion for every even `4000 < n ≤ 20000`,
  by a 16000-entry certificate table `(n, m)` over
  `n = 4001..20000` in thirty-two chunks of 500,
  kernel-checked validity and coverage (odd
  entries are dummies, excluded by the hypothesis;
  every genuine witness has `m ≤ 105`; primality
  by an own trial-division test, divisors `2..141`,
  soundness proved);
* a criterion restating the hypotheses for a
  given `m`;
* infinite families `n = p + 3` and `n = p + 5`
  for odd prime `p` (witnesses `m = 2`, `m = 3`);
* necessary conditions on any witness for even
  `n`: `m ^ 2 ≤ 2 * n + 1`, `2 * m - 1 < n`,
  `(4 * m - 1) % 4 = 3`, `n - (2 * m - 1)` odd,
  hence at least `3`.

Even `n > 20000` outside the families/criterion
and the full H1 are untouched. Definitions are
standard. User steer 2026-12-23 "Chose easy
problems" applied by finishing this already-leased
problem at modest scope (no range expansion).

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (4m27s,
checker-output-60.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, family_three, family_five,
necessary_of_witness and H1_subcase, [propext]
for criterion and table1_check, none for
table1_cov. `maxRecDepth` raised and
`decide +kernel` disclosed in the file; three
unused-variable linter warnings. Compile: first
run one proof-script error (missing `m ≤ 200`
certificate bound for the `4 * m - 1` primality
bound), fixed, no statement change.

Crowding unverified (desk metadata carries no
open-PR count); handoffs/reviews not read or
used; nothing submitted upstream (no fork).
