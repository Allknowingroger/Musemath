# oeis-a360821.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `a` there is `b > a` with
`b^2 + 1` prime (Landau-type). Bounded genuine-solve
attempt under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer (eight scout
batches; mo-375295 scaling search empty,
oeis-a110073 structural analysis incomplete) found
no elementary full proof. Honestly non-progress
subcases:

* conclusion for every `a ≤ 2000`, by a
  2001-entry certificate table `(a, b, w, fac)`
  in nine chunks of at most 250, kernel-checked
  validity and coverage; `fac` is the
  factorisation of `(b^2+1)-1 = b^2` into primes
  `≤ 5000` (own trial-division test, soundness
  proved) and `w` is a Lucas witness (max 23)
  checked by own binary modular exponentiation,
  soundness via Mathlib `lucas_primality`;
* criterion: `(a+1)^2 + 1` prime gives the
  conclusion;
* necessary condition: any witness `b > 1` with
  `b^2+1` prime is even.

`a > 2000` outside the criterion and the full H1
are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (43s,
checker-output-125.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, one linter warning.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h1_subcase,
[propext, Quot.sound] criterion_succ,
[propext] table1_check, none table1_cov.
Compile: first run machinery-slice error only
(duplicated comment tail), fixed, no statement
change; final 43s. Machinery adapted from own
earlier entry oeis-a053001.R2.H1 (entry 312),
disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 313 behind 312.
