# oeis-a343387.R1.H2 — subcases (explicitly non-progress)

Stated H2: `300 < n` implies there exist
`x y z` with `0 < y`, `0 < z` and
`x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n`
(natural division). Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `300 < n ≤ 10000`, by a
  9700-entry witness table `(n, x, y, z)` over
  `n = 301..10000` in thirty-nine chunks of at
  most 250, kernel-checked validity and
  coverage (witnesses `x ≤ 100`, `y ≤ 141`,
  `z ≤ 11`);
* families `n = t ^ 2` (`y = z = 1`) and
  `n = t ^ 2 + 4` (`y = z = 2`);
* necessary: `x ^ 2 ≤ n`, `y ^ 2 ≤ 2 * n + 1`,
  `z ^ 4 ≤ 8 * n + 7`.

`n > 10000` outside the families and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (57s, checker-output-72.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed. Axioms
[propext, Quot.sound] finite_range/H2_subcase,
[propext, Classical.choice, Quot.sound]
families/necessary_of_witness, [propext]
table1_check, none table1_cov. Compile passed
first full run, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 260 behind 259.
