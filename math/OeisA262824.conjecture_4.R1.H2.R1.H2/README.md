# OeisA262824.conjecture_4.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `5149 < n`, there are naturals
`w x y z` with `n = w^2 + x^3 + 2*y^3 + 6*z^4`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer, first easy candidate in one scout batch,
taken on its dealt lease. Honestly non-progress
subcases:

* conclusion for `5149 < n ≤ 10149`, by a
  5000-entry witness table in twenty chunks of
  250, kernel-checked validity and coverage;
* infinite family `n = t^2` for `72 ≤ t`;
* necessary bounds on any witness.

`n > 10149` outside the family and full H2 are
untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (25s, checker-output-98.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and `decide +kernel`
disclosed; no warnings. Axioms
[propext, Quot.sound] finite_range/h2_subcase,
[propext, Classical.choice, Quot.sound]
family/necessary_of_witness, [propext]
table1_check, none table1_cov.
Compile: first runs proof-script errors only
(range-membership form), fixed, no statement
change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 286 behind 285.
