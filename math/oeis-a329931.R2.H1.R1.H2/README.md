# oeis-a329931.R2.H1.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `15 ≤ n`, there is a prime `p`
with `n ^ 3 - n < p < n ^ 3`.
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer as a stored
fallback (assessed in iteration 91) after four
scout batches yielded no easy candidate, leased
explicitly. Honestly non-progress subcases:

* conclusion for `15 ≤ n ≤ 50`, by a 36-entry
  witness table in four chunks of 9,
  kernel-checked validity and coverage;
  primality by an own trial-division test
  (divisors `2..354`, soundness proved, adapted
  from my own earlier entry oeis-a308416.R1.H2);
* criterion: `n ^ 3 - 2` prime (for `2 < n`)
  gives the conclusion;
* necessary conditions: any witness prime is
  odd and exceeds `n ^ 2` for `2 ≤ n`.

`n > 50` outside the criterion and full H2 are
untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (36s, checker-output-100.txt
in loop workspace; worst chunk probed first),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`/`maxHeartbeats`
and `decide +kernel` disclosed; one unused-variable
linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h2_subcase,
[propext, Quot.sound] criterion, [propext]
table1_check, none table1_cov.
Compile: first design `n ≤ 100`, chunks of 22,
divisors `2..1000` heartbeat-timed-out then
OOM-killed on probe; bound/chunk/divisors cut
substantially to `n ≤ 50`, chunks of 9,
divisors `2..354` in one redesign; then
proof-script errors only in criterion/necessary
lemmas, fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 5). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 288 behind 287.
