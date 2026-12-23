# OeisA109908.conjecture.R1.H3 — subcases (explicitly non-progress)

Stated H3: for `3 < 2 * t + 1`, if `2 * t - 1`
and `4 * t - 3` are both non-prime, there are
`u < t` and a prime `p` with
`p + 1 + u * (u + 1) = t * (t + 1)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `t ≤ 5000` under the
  stated hypotheses, by a 4999-entry certificate
  table `(t, tag, u, p, a, fac)` in twenty chunks
  of at most 250, kernel-checked validity and
  coverage; dummy entries (`tag = 0`) certify a
  hypothesis fails (`2 * t - 1` or `4 * t - 3`
  prime, own trial-division test, soundness
  proved), witness entries (`tag = 1`, `u ≤ 278`)
  certify `p` prime by a Lucas witness `a ≤ 67`,
  prime factors of `p - 1` all `≤ 5000` certified
  by own trial-division test, checked by own
  binary modular exponentiation, soundness via
  Mathlib's `lucas_primality`;
* criteria: `u = 0` or `u = 1` when the
  corresponding value is prime;
* necessary bounds for any witness.

`t > 5000` outside the criteria and full H3
untouched. Definitions standard.
Powmod/Lucas/trial-division machinery adapted
from my own earlier entries oeis-a264904.R1.H2,
oeis-a219923.R1.H2.R1.H2 and
oeis-a081515.R1.H2.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m49s, checker-output-89.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`, raised
`maxRecDepth` and `decide +kernel` disclosed;
one linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_zero/necessary_of_witness/
H3_subcase, [propext] table1_check, none
table1_cov. Compile: first runs proof-script
errors only (hypothesis shadowing in dispatch,
powmod_lt argument count, renamed hypothesis),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 18). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 277 behind 276.
