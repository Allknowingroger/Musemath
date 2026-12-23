# mo-273976.R1.H1 — subcases (explicitly non-progress)

Stated H1: `∀ p q : ℕ, p.Prime → q.Prime →
(2 ^ p - 1).factorization q ≤ 2`.
User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer.  Eight scout batches searched for a
genuinely tractable full, disproof or
structural target.  For this problem a
counterexample search found none: for
every prime `q ≤ 5,000,000` and prime
`p ∣ q - 1`, `2 ^ p ≠ 1 [MOD q ^ 3]`.
Structural fact proved: an odd prime
`q ∣ 2 ^ p - 1` with `p` prime forces
`p ∣ q - 1` (order of 2 mod q).  Other
candidates analysed: central-binomial
prime pair oeis-a070542.R1.H2 (Bertrand
prime does not guarantee the complementary
prime/divisibility), oeis-a387197.R1.H2
(no covering modulus; only `k = 84` in
range had the first value prime).
No elementary full proof was found, so
this fallback is honestly labelled
non-progress, taken on its dealt lease.
Explicitly non-progress subcases:

* conclusion for every prime `q ≤ 5000`,
  all primes `p`, by a 5001-entry
  certificate table over `q = 0..5000` in
  twenty-one chunks of at most 250,
  kernel-checked validity and coverage;
  prime `q` entries give the factorisation
  of `q - 1` (own trial-division primality,
  soundness proved) and check
  `powmod 2 (q ^ 3) r ≠ 1` for each prime
  factor `r` of `q - 1` (own binary modular
  exponentiation, soundness proved);
* criterion: `powmod 2 (q ^ 3) p ≠ 1`
  gives the conclusion for any primes
  `p, q`;
* necessary conditions:
  `3 ≤ (2 ^ p - 1).factorization q` forces
  `q ≠ 2` and `p ∣ q - 1`.

Prime `q > 5000` outside the criterion
and the full H1 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (37s,
checker-output-123.txt in loop workspace;
first runs proof-script errors only —
machinery slice name clash, projections,
ModEq direction, obtain patterns — fixed,
no statement change), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`/
`maxHeartbeats` and `decide +kernel`
disclosed, six linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_ge/
h1_subcase, [propext] table1_check,
none table1_cov.
Machinery adapted from own earlier entries
oeis-a006521.R1.H1 (powmod) and
oeis-a308416.R1.H2 (trial division),
disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 21).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 311 behind 310.
