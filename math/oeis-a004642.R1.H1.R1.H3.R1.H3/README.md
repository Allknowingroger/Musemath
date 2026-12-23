# oeis-a004642.R1.H1.R1.H3.R1.H3 — subcases (explicitly non-progress)

Stated H3: for every `n > 15` with
`n % 39366` in the stated 32-residue list,
`0 ∈ Nat.digits 3 (2 ^ n)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (scout cap ~4 strict,
one batch, first easy candidate taken on
its dealt lease). Honestly non-progress
subcases:

* conclusion for every `15 < n ≤ 39366`
  with `n % 39366` in the residue list, by
  a 32-entry table (all listed residues,
  the full first period), kernel-checked
  digit membership; coverage analytic
  since `n < 39366` in the non-vacuous
  case gives `n % 39366 = n`;
* digit-position criterion: `3 ^ j ≤ 2 ^ n`
  and `(2 ^ n / 3 ^ j) % 3 = 0` imply the
  conclusion;
* necessary conditions: a zero digit
  occurs at some such position `j`.

`n > 39366` outside the criterion and the
full H3 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (about 6s,
checker-output-118.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, no warnings.
Axioms [propext, Classical.choice,
Quot.sound] for finite_range,
criterion_position, necessary_of_mem,
h3_subcase and table1_check. Compile:
modest bound `n ≤ 10000` probed first
(about 6s), expanded to the full first
period in one redesign, then a
deprecation warning removed, no statement
change. Digit machinery adapted from my
own earlier entry oeis-a245852.R1.H1
(entry 298).

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 1).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 306 behind 305.
