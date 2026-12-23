# oeis-a338103.R1.H2 — subcases (explicitly non-progress)

Stated H2: every positive `n` with `n % 8 ≠ 0`,
`n % 8 ≠ 2` and no representation
`n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2` with
`x + 2 * y + 3 * z = 4 ^ k`, `1 ≤ k`, satisfies
`n ≤ 4627`. Bounded audit found no elementary
full proof. Chosen under the user's 2026-12-23
easy-problem steer. Honestly non-progress
subcases:

* every `4628 ≤ n ≤ 10000` with `n % 8 ≠ 0` and
  `n % 8 ≠ 2` has such a representation, by a
  5373-entry witness table `(n, x, y, z, w, k)`
  over `n = 4628..10000` in twenty-two chunks of
  at most 250, kernel-checked validity and
  coverage (residue 0/2 entries are dummies);
* hence no member of the stated set lies in
  `4628..10000`;
* family `n = w ^ 2 + 256` (`x = 16`, `y = z = 0`,
  `k = 2`);
* necessary: each of `x ^ 2`, `y ^ 2`, `z ^ 2`,
  `w ^ 2` is at most `n`.

`n > 10000` outside the family and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (81s, checker-output-84.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed; two linter warnings
(unused variable, push_neg deprecation). Axioms
[propext, Quot.sound] finite_range/H2_subcase,
[propext, Classical.choice, Quot.sound]
family/necessary_of_witness, [propext]
table1_check, none table1_cov. Compile passed
first full run, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 272 behind 271.
