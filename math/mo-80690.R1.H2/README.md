# mo-80690.R1.H2 — subcases (explicitly non-progress)

Stated H2: `10000 < n` implies positive `x y z`
with `4 / n = 1 / x + 1 / y + 1 / z` in `ℚ`
(Erdős–Straus form). Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `10000 < n ≤ 15000`, by a
  5000-entry witness table `(n, x, y, z)` over
  `n = 10001..15000` in twenty chunks of 250,
  kernel-checked validity (cross-multiplied
  identity) and coverage;
* families: even `n = 2m` (`m > 0`) and
  `n = 3t + 2`;
* necessary: `n < 4x`, `n < 4y`, `n < 4z`.

`n > 15000` outside the families and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (28s, checker-output-71.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/family_even/family_three_two/
necessary_of_witness/H2_subcase, none
table1_check/table1_cov. Compile: proof-script
errors only (table-concatenation simp timeout
replaced by explicit append rewrites;
field_simp/div_lt forms), fixed, no statement
change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 259 behind 258.
