# oeis-a306400.R1.H2 — subcases (explicitly non-progress)

Stated H2: for prime `p > 1000` with
`p % 6 = 5`, there is a prime `q` with
`p + q ^ 2 - 1` and `p + q ^ 2 + 1` prime.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for `1000 < p ≤ 1492`, by a
  492-entry witness table over
  `p = 1001..1492` in four chunks of 123,
  kernel-checked validity and coverage
  (dummy entries certify `p % 6 ≠ 5` or a
  proper divisor of `p`); primality by own
  trial division (divisors `2..210`, soundness
  proved, adapted from my own earlier entry
  oeis-a308416.R1.H2), `q ≤ 199` in range;
* criterion: any such prime `q` gives the
  conclusion;
* necessary conditions: any witness `q`
  is `2` or odd, and `p ≤ p + q ^ 2 - 1`.

`p > 1492` outside the criterion and full H2
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (17s, checker-output-102.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; one linter warning.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/h2_subcase, [propext] criterion,
[propext, Quot.sound] necessary_of_witness,
[propext] table1_check, none table1_cov.
Compile: first runs proof-script errors only
(projections, Odd form, bound steps), fixed,
no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 290 behind 289.
