# oeis-a230230.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `n` with `3 < n` and
`1003 < n`, there are primes `p q` with
`p + q = 2 * n`, `Nat.Prime (3 * p - 10)` and
`Nat.Prime (3 * q + 10)`. Bounded audit found
no elementary full proof (Goldbach-like).
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `1003 < n ≤ 3000`, by a
  1997-entry witness table `(n, p)` in eight
  chunks of at most 250, kernel-checked validity
  and coverage (`q = 2 * n - p`); primality by an
  own trial-division test (divisors `2..200`,
  soundness proved);
* criterion: any such prime quadruple gives the
  conclusion;
* necessary conditions: any witnesses `p q` are
  both odd, `5 ≤ p`, and `p, q < 2 * n`.

`n > 3000` outside the criterion and the full H2
are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m41s, checker-output-94.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/h2_subcase, [propext, Quot.sound]
criterion/necessary_of_witness, none
table1_check/table1_cov. Compile: first run at
bound 5000 took 5m40s and had proof-script errors
in necessary_of_witness only; bound reduced to
3000 and fixed, no statement change. A service
restart interrupted an earlier compile attempt
with no output; rerun completed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 282 behind 281.
