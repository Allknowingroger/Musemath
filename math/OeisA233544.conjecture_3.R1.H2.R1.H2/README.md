# OeisA233544.conjecture_3.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for odd `n > 401` there are
`k r` with `0 < r`,
`k = r ^ 2 ∨ k = 2 * r ^ 2`, `k + 2 < n`,
and `σ 1 k + (n - k).totient ^ 2` prime
whenever it exceeds `2` and is odd
(`σ` is `ArithmeticFunction.sigma`).
Bounded audit found no elementary full
proof. Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate
in scout batch a, taken on its dealt
lease). Honestly non-progress subcases:

* conclusion for every odd
  `401 < n ≤ 5401`, by a 2500-entry
  certificate table
  `(n, k, r, facK, facM, a, facV)` in ten
  chunks of 250, kernel-checked validity
  and coverage: `facK`/`facM` are prime
  factorisations of `k` and `n - k` (own
  trial-division primality, soundness
  proved) giving `σ 1 k` and
  `(n - k).totient` by proved product
  formulas, and the value
  `v = σ 1 k + (n - k).totient ^ 2` is
  certified prime by a Lucas witness `a`
  with prime factors of `v - 1` all
  `≤ 5000`, checked by own binary modular
  exponentiation, soundness via Mathlib
  `lucas_primality` (in fact `v` itself
  is prime in the whole range);
* criterion: any such `k r` with the
  value prime gives the conclusion;
* necessary bounds for any witness.

Odd `n > 5401` outside the criterion and
the full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m30s,
checker-output-120.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, one linter
warning. Axioms
[propext, Classical.choice, Quot.sound]
for finite_range/criterion/
necessary_of_witness/h2_subcase,
[propext] for table1_check, none for
table1_cov. Compile: first runs
proof-script errors only (obtain pattern
count, a table entry whose `n - k`
factorisation had a prime factor
`5081 > 5000` — witness selection
constrained and regenerated, coverage
recursion depth, necessary-lemma omega
form, Lucas rewrite form), fixed, no
statement change; final 1m30s. Machinery
adapted from own earlier entries
OeisA109908.conjecture.R1.H3,
oeis-a334339.R1.H1 and
oeis-a262982.R2.H2, disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 308 behind 307.
