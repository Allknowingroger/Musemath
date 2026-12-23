# oeis-a219923.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: `623 < n` and `1773 < n` imply there
exist `0 < x`, `0 < y` with `n = x + y`,
`(x - 1).Prime`, `(x + 1).Prime` and
`(2 * x * y + 1).Prime`. Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `1773 < n ≤ 5000`, by a
  3227-entry certificate table `(n, x, a, fac)`
  (`y = n - x`) in thirteen chunks of at most 250,
  kernel-checked validity and coverage; `x - 1`,
  `x + 1` and `fac` primes `≤ 5000` by own
  trial-division test (soundness proved),
  `2 * x * y + 1` by Lucas witness `a` via own
  binary powmod and Mathlib `lucas_primality`
  (witness prime `≤ 5268001`, `a ≤ 69`);
* criteria `x = 4` (`8 * n - 31` prime) and
  `x = 6` (`12 * n - 71` prime);
* necessary: `Even x`, `4 ≤ x`, `x < n`.

`n > 5000` outside the criteria and full H2
untouched. Definitions standard. Powmod/Lucas
machinery adapted from my own earlier entries
oeis-a264904.R1.H2 and oeis-a065382.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m26s, checker-output-73.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`, `maxRecDepth`
raised and `decide +kernel` disclosed, one linter
warning. Axioms [propext, Classical.choice,
Quot.sound] finite_range/criterion_four/
criterion_six/H2_subcase, [propext, Quot.sound]
necessary_of_witness, [propext] table1_check,
none table1_cov. Compile: first runs proof-script
errors only (positivity, folded-definition rewrite,
missing bound, parity elimination, print-line
regex), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 261 behind 260.
