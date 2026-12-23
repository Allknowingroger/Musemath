# oeis-a271714.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `n > 300`, if `0 < n` then
there are `w x y z` with `0 < w`,
`n = w^2 + x^2 + y^2 + z^2` and
`IsSquare ((10*w + 5*x)^2 + (12*y + 36*z)^2)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `300 < n ≤ 10000`, by a
  9700-entry witness table `(n, w, x, y, z, s)`
  in thirty-nine chunks of at most 250,
  kernel-checked validity and coverage;
* criterion: any `n = w^2 + x^2` with `0 < w`
  satisfies the conclusion (`y = z = 0`);
* infinite family `n = t^2`, `t ≥ 18`;
* necessary bounds: each square at most `n`.

`n > 10000` outside the criterion/family and the
full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (59s, checker-output-93.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Quot.sound] finite_range/h2_subcase,
[propext] criterion/table1_check,
[propext, Classical.choice, Quot.sound]
family/necessary_of_witness, none table1_cov.
Compile: first run proof-script errors only
(square-root equality form, family criterion
instantiation), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 281 behind 280.
