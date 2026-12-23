# oeis-a072868.R1.H2 — subcases (explicitly non-progress)

Stated H2: for even `k >= 1` that is not a power
of two, `sigma 1 (sigma 1 k - k) != k`.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
oeis-a092356 odd abundancy, no example for odd
`k` in 3..29 with `m <= 200000` in either
disjunct and the `k = 3` second form is the odd
perfect problem; this aliquot statement, no
counterexample for even `k < 1000000`, abundant
case easy but deficient amicable-type core hard;
arxiv-2511.19744 prime-step unboundedness needs
Euclid/Sophie-type prime values; Erdos470
quasiperfect existential, no witness
`n <= 5000000`; oeis-a351832 sixth-power
representation reduces to elliptic/sum-of-cubes;
oeis-a064807 odd-core even abundancy, no
counterexample `core <= 2000000`,
odd-multiperfect strength; the rest
definition-opaque or research-level) found no
elementary full proof. Honestly non-progress
subcases:

* conclusion for every even `k <= 4000` that is
  not a power of two, by a 2000-entry certificate
  table `(i, fac k, fac (sigma 1 k - k))` for
  `k = 2i` in eight chunks of 250, kernel-checked
  validity and coverage; factorisations into
  primes `<= 10000` by own trial division,
  soundness proved, `sigma` by a proved product
  formula (powers of two are dummy entries);
* criterion: abundant `k` gives the conclusion;
* necessary conditions from equality for
  `k >= 1`: `sigma 1 k < 2k`,
  `sigma 1 k - k < k`, `1 < sigma 1 k - k`;
* sharpness: equality at excluded `k = 4, 8`.

Even `k > 4000` outside the criterion and the
full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (39s,
checker-output-132.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, no linter
warnings. Axioms: finite_range/
criterion_abundant/necessary_of_eq/
example_four/h2_subcase
[propext, Classical.choice, Quot.sound],
table1_check [propext, Quot.sound],
table1_cov none.
Compile: first runs proof-script errors only
(machinery slice carried old Entry abbrev,
Even witness `i+i` vs `2*i` unification timeout,
projection/identifier forms), fixed, no
statement change; final 39s.
Machinery adapted from own entry
oeis-a191363.R1.H1 (entry 314), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 320 behind 319.
