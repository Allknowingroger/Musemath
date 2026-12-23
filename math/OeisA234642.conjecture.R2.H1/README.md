# OeisA234642.conjecture.R2.H1 — subcases (explicitly non-progress)

Stated H1: for every `t` with `8 ≤ t` and
`¬ t.Prime`, there exist primes `p ≤ q`
with `5 ≤ p` and `p + q = 2 * t`.
Bounded audit found no elementary full proof
(Goldbach-type). Chosen under the user's
2026-12-23 easy-problem steer (scout cap ~4
strict, three batches, first easy candidate
in batch c taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `8 ≤ t ≤ 5000` with
  `¬ t.Prime`, by a 5001-entry witness table
  `(t, p)` over `t = 0..5000` in twenty-one
  chunks of at most 250, kernel-checked
  validity and coverage (dummy entries
  `p = 0` certify `t < 8` or `t` prime;
  `q = 2 * t - p`, `p ≤ 173`); primality by
  an own trial-division test (divisors
  `2..200`, soundness proved);
* criterion: any such prime pair gives the
  conclusion;
* necessary conditions: any witness `p, q`
  are odd and at least `5`.

`t > 5000` outside the criterion and the
full H1 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m5s,
checker-output-117.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; one
unused-variable linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/h1_subcase, [propext] criterion,
[propext, Quot.sound] necessary_of_witness,
none table1_check/table1_cov. Compile: first
run proof-script error only (dispatch
hypothesis shadowed `h8`), fixed, no
statement change. Trial-division machinery
adapted from my own earlier entry
oeis-a308416.R1.H2 (entry 280).

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 28).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 305 behind 304.
