# oeis-a387947.R2.H1 — subcases (explicitly non-progress)

Stated H1: for odd `n > 100` such that no odd
prime divisor `p` of `n` has `n / p ∣ p - 2`,
there are `d e r s` with `1 < d`, `1 < e`,
`n = d * e`, `r` and `s` prime, `2 < s < r`,
`r ≤ n`, `d ∣ r - s` and `e ∣ r + s - 2`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `100 < n ≤ 5000` under
  the stated hypotheses, by a 5001-entry
  certificate table over `n = 0..5000` in
  twenty-one chunks of at most 250,
  kernel-checked validity and coverage
  (dummy entries certify `n ≤ 100`, `n` even,
  or a prime divisor violating the hypothesis;
  witness entries give `d, e, r, s`);
  primality by an own trial-division test
  (divisors `2..70`, soundness proved);
* criterion: any such quadruple gives the
  conclusion;
* necessary conditions on any witness.

`n > 5000` outside the criterion and the full
H1 are untouched. Explicitly non-progress.
Definitions standard (`Nat.Prime`, `Odd`).
Trial-division machinery adapted from my own
earlier entry oeis-a308416.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (53s, checker-output-96.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth`/`maxHeartbeats` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h1_subcase,
[propext] criterion, none
table1_check/table1_cov.
Compile: first runs proof-script errors only
(Bool conjunction destructuring, missing bound,
interval_cases dispatch), fixed, no statement
change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 284 behind 283.
