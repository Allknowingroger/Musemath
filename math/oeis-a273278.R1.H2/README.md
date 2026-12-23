# oeis-a273278.R1.H2 — subcases (explicitly non-progress)

Stated H2: every `m` with `m % 8 = 7` is
`x^2 + y^2 + z^2 + w^2` with
`x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2` a square.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `m ≤ 9999` with
  `m % 8 = 7`, by a 1250-entry witness table
  in five chunks of 250, kernel-checked
  validity and coverage;
* scaling criterion: a solution for `m`
  scales to `t^2 * m` for any `t`;
* necessary bounds: each square at most `m`.

`m > 9999` outside the scaling family and
full H2 are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (12s, checker-output-104.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Quot.sound]
finite_range/h2_subcase,
[propext, Classical.choice, Quot.sound]
criterion_scale/necessary_of_witness,
[propext] table1_check, none table1_cov.
Compile: first run proof-script error only
(scaling rewrite), fixed by linear_combination,
no statement change; final 12s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 292 behind 291.
