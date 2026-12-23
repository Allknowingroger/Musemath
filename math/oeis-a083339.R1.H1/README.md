# oeis-a083339.R1.H1 — subcases (explicitly non-progress)

Stated H1: for `6 <= m` with `m % 4 = 0`,
there are primes `q r` with `q + r = m`
(Goldbach-type).
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
oeis-a387947 two primes `= 1 [MOD p]` below
`p^2` holds for `p < 20000` with minimum
count 2 at `p = 7`, but cyclotomic prime
divisors give the congruence without the size
bound or two distinct primes elementarily,
Linnik-type; oeis-a007366 Carmichael
totient-preimage type, no size-2 preimage
satisfying its conditions with `m <= 300000`,
the `49 -> 43` replacement working only in a
subcase; Erdos324 quintic, no small
solutions, no elementary argument; the rest
definition-opaque or research-level) found
no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `6 <= m <= 4004` with
  `m % 4 = 0` (`m = 4 * j + 8`, `j < 1000`),
  by a 1000-entry certificate table
  `(j, q, r)` in four chunks of 250,
  kernel-checked validity and coverage;
  primality by own trial division,
  soundness proved;
* criterion: any prime pair summing to `m`
  gives the conclusion;
* necessary conditions: any witness pair
  for `8 <= m` has both primes odd.

`m > 4004` outside the criterion and the full
H1 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (22s,
checker-output-130.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, no linter
warnings. Axioms: finite_range/
necessary_of_witness/h1_subcase
[propext, Classical.choice, Quot.sound],
criterion [propext], table1_check/table1_cov
none.
Compile: first runs proof-script errors only
(range-split recursion depth, `eq_two_or_odd`
form, entry projection association), fixed
with a helper lemma and case split, no
statement change; final 22s.
Machinery adapted from own entry
oeis-a228431.R1.H2 (entry 316, trial
division), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 16).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 318 behind 317.
