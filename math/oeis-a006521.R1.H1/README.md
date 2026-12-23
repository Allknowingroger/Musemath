# oeis-a006521.R1.H1 — subcases (explicitly non-progress)

Stated H1: for prime `p > 10000` with
`p ^ 2 ∣ 2 ^ (p - 1) - 1` (Wieferich), every
`0 < n` with `n ∣ 2 ^ n + 1` satisfies
`¬ p ∣ 2 ^ n + 1`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease after
four batches). Honestly non-progress subcases:

* conclusion for `10000 < p ≤ 20000`, by a
  5000-entry certificate table over odd
  `p = 10001 + 2 * i`, `i < 5000`, in twenty
  chunks of 250, kernel-checked validity and
  coverage; each entry certifies `p` composite
  (proper divisor) or non-Wieferich
  (`powmod 2 (p * p) (p - 1) ≠ 1`, own binary
  modular exponentiation, soundness proved,
  adapted from my own earlier entry
  oeis-a219923.R1.H2.R1.H2);
* criterion: non-Wieferich `p` gives the
  conclusion vacuously;
* necessary conditions: if `p > 10000`,
  `0 < n`, `n ∣ 2 ^ n + 1` and `p ∣ 2 ^ n + 1`
  then `n` is odd, `3 ≤ n`, `p ≤ 2 ^ n + 1`
  and `2 ^ n ≡ p - 1 [MOD p]`.

`p > 20000` outside the criterion and full H1
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (23s, checker-output-101.txt
in loop workspace; worst chunk probed first, 5s),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`/`maxHeartbeats`
and `decide +kernel` disclosed; two linter warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h1_subcase,
[propext] criterion, none table1_check/table1_cov.
Compile: first runs proof-script errors only
(dispatch indentation, Even/dvd_sub/ModEq lemma
names), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 289 behind 288.
