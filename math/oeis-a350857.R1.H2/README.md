# oeis-a350857.R1.H2 — subcases (explicitly non-progress)

Stated H2: every odd `n ≠ 95, 255` that is not a
sum of two squares has a representation
`n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2` with
`IsSquare w ∨ IsSquare x`. Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* every odd `n ≤ 10000`, `n ≠ 95, 255`, has such
  a representation (not-sum-of-two-squares
  hypothesis not needed), by a 10000-entry witness
  table `(n, w, x, y, z)` over `n = 1..10000` in
  forty chunks of 250, kernel-checked validity
  and coverage (even entries and 95, 255 dummies);
* family `n = t ^ 2 + 3` (`w = 1`, `x = 0`,
  `y = t`, `z = 1`);
* necessary: `2 * w ^ 4`, `x ^ 4`, `y ^ 2`,
  `z ^ 2` each at most `n`.

Odd `n > 10000` outside the family and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m44s, checker-output-87.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed; one linter warning
(unused variable). Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/H2_subcase,
[propext] family/table1_check, none table1_cov.
Compile: first run one proof-script error
(hypothesis consumed by obtain), fixed, no
statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 275 behind 274.
