# oeis-a053001.R2.H1 — subcases (explicitly non-progress)

Stated H1: for every `1 ≤ N < 10^12` there is a
prime `p` with `N^2 < p < (N+1)^2`
(Legendre-type). Bounded genuine-solve attempt
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer (eight scout
batches; Sierpinski covering sets incomplete,
Wolstenholme counterexample search empty,
binomial-AP families analysed) found no
elementary full proof. Honestly non-progress
subcases:

* conclusion for every `1 ≤ N ≤ 2000`, by a
  2000-entry certificate table `(N, p, a, fac)`
  in eight chunks of 250, kernel-checked
  validity and coverage; `fac` is the
  factorisation of `p - 1` into primes `≤ 5000`
  (own trial-division test, soundness proved;
  witnesses chosen with `p - 1` 5000-smooth)
  and `a` is a Lucas witness (max 47) checked
  by own binary modular exponentiation,
  soundness via Mathlib `lucas_primality`;
* criteria: `N^2 + 1` prime, or `(N+1)^2 - 1`
  prime, each give the conclusion;
* necessary conditions on any witness prime
  (for `2 ≤ N`): `p` odd and `N < p`.

`N > 2000` outside the criteria and the full H1
are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (59s,
checker-output-124.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, two linter
warnings. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range/criterion_succ/
necessary_of_witness/h1_subcase,
[propext, Quot.sound] for criterion_pred,
[propext] for table1_check, none for
table1_cov. Compile: first full run
proof-script error only (criterion_pred
arithmetic, fixed with explicit expansion),
no statement change; final 59s. Machinery
adapted from own earlier entry
oeis-a065382.R1.H2.R1.H2 (entry 299),
disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 312 behind 311.
