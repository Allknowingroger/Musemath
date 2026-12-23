# oeis-a283273.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `n > 300` with
`n % 8 = 2 ∨ n % 8 = 6`, there are integers
`x y`, a natural `z` and an integer `t` with
`(n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2` and
`x + 2 * y + 3 * z = t ^ 2 ∨
 x + 2 * y + 3 * z = 2 * t ^ 2`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `300 < n ≤ 10000` with
  `n % 8 = 2 ∨ n % 8 = 6`, by a 9700-entry
  witness table `(n, x+100, y+100, z, t, tag)`
  in thirty-nine chunks of at most 250,
  kernel-checked validity and coverage
  (entries with other residues are dummies;
  tag 0 means the linear form is `t ^ 2`,
  tag 1 means it is `2 * t ^ 2`);
* infinite family `n = (u ^ 2 - 5) ^ 2 + 2`
  for `u ≥ 6`, `u % 8 = 5` (so `n > 300`,
  `n % 8 = 2`), via `x = u ^ 2 - 5, y = 1,
  z = 1`, linear form `u ^ 2`;
* necessary bounds: each square at most `n`.

`n > 10000` outside the family and the full H2
are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m18s, checker-output-91.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxHeartbeats`/`maxRecDepth` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Quot.sound] finite_range/H2_subcase,
[propext, Classical.choice, Quot.sound]
family/necessary_of_witness, [propext]
table1_check, none table1_cov. Compile: first
runs proof-script errors only (range-membership
form, table conjunction nesting, family bound),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 3). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 279 behind 278.
