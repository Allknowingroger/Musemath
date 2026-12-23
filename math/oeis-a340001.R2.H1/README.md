# oeis-a340001.R2.H1 — subcases (explicitly non-progress)

Stated H1: for every even `r` with `8 ≤ r` and
`r ≤ 4*10^18`, there are primes `x < y` with
`x + y = r`. Bounded audit found no elementary
full proof. Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every even `8 ≤ r ≤ 10008`,
  by a 5001-entry witness table `(i, x)`,
  `r = 8 + 2*i`, in twenty-one chunks of at
  most 250, kernel-checked validity and
  coverage; primality by an own trial-division
  test (divisors `2..101`, soundness proved,
  adapted from own entry oeis-a308416.R1.H2);
* criterion: a prime `x < r - x` with `r - x`
  prime gives the conclusion;
* necessary conditions: any such `x, y` are
  odd and at least `3`.

Even `r > 10008` outside the criterion and
full H1 are untouched. Explicitly
non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (88s, checker-output-106.txt
in loop workspace; representative full chunk
probed first, 13s), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h1_subcase,
[propext, Quot.sound] criterion, none
table1_check/table1_cov.
Compile: first runs proof-script errors only
(trial-division range bound, missing index
bound, Odd form), fixed, no statement change;
final 88s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 9). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 294 behind 293.
