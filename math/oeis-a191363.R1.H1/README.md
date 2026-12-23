# oeis-a191363.R1.H1 — subcases (explicitly non-progress)

Stated H1: for odd `u > 1` that is not a prime
power, `sigma 1 u + 2 != 2 * u`.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches; Mersenne
trinomial candidate composite at first case
n=107 with no elementary divisor argument,
triangular divisor-count prime cases resisted
construction, sigma equation search to 500000
found only the excluded prime power u=3)
found no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `u <= 5000`, by a
  2500-entry certificate table `(i, fac)` for
  `u = 2i+1` in ten chunks of 250,
  kernel-checked validity and coverage;
  `fac` is the prime factorisation of `u`
  (primes `<= 5000`, own trial-division test,
  soundness proved), giving `sigma 1 u` by a
  proved product formula (entry `u = 3` is a
  dummy: equality holds but it is a prime
  power, excluded by hypothesis);
* criterion: distinct odd primes `p q` give
  the conclusion, since equality would force
  `(p-1)*(q-1) = 4`;
* necessary conditions from equality for odd
  `u > 1`: `4 | sigma 1 u`, and prime `u`
  forces `u = 3`;
* sharpness: `u = 3` satisfies equality.

`u > 5000` outside the criterion and the full
H1 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (31s,
checker-output-126.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, three linter
warnings. Axioms [propext, Classical.choice,
Quot.sound] finite_range/criterion_semiprime/
necessary_of_eq/example_three/h1_subcase,
[propext] table1_check, none table1_cov.
Compile: first runs table-design errors only
(even equality cases 10, 136 in an all-u
table, then odd range overshoot to 9999 with
prime factors >5000), fixed by odd-index
table to 5000, no statement change; final
31s. Machinery adapted from own earlier entry
OeisA233544.conjecture_3.R1.H2.R1.H2
(entry 308), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 31).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 314 behind 313.
