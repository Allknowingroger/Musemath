# OeisA262781.conjecture_2.R2.H2 — subcases (explicitly non-progress)

Stated H2: for `5948 < n`, there are primes
`p₁ < p₂ < p₃` such that for each `p` among them
there are naturals `x z`, `0 < z`, with
`n = p * (p - 1) + (x ^ 2 + z * z.totient)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer, first easy candidate in one scout batch,
taken on its dealt lease. Honestly non-progress
subcases:

* conclusion for `5948 < n ≤ 10948`, by a
  5000-entry witness table in twenty chunks of
  250, kernel-checked validity and coverage;
  primality by an own trial-division test
  (divisors `2..200`, soundness proved, adapted
  from my own earlier entry oeis-a308416.R1.H2),
  totient values checked in the entry checker;
* criterion: any such prime triple gives the
  conclusion;
* necessary bounds: each such prime `p`
  satisfies `p * (p - 1) < n`.

`n > 10948` outside the criterion and full H2
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (92s, checker-output-99.txt
in loop workspace; representative first chunk
probed first, 18s), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and `decide +kernel`
disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase/table1_check, none table1_cov.
Compile: first full run proof-script errors only
(conjunction destructuring, missing prime bound),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 18). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 287 behind 286.
