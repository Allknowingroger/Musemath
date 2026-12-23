# oeis-a067843.R1.H1 — subcases (explicitly non-progress)

Stated H1: `∀ q : ℕ, q.Prime → q % 4 = 3 →
Nat.totient (2 * q - 3) + 3 ≠ q`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch a,
taken on its dealt lease). Honestly
non-progress subcases:

* conclusion for every prime `q ≤ 5000` with
  `q % 4 = 3`, by a 5001-entry certificate
  table `(q, d, fac)` over `q = 0..5000` in
  twenty-one chunks of at most 250,
  kernel-checked validity and coverage; dummy
  entries certify `q % 4 ≠ 3` or a proper
  divisor `d` of `q`, witness entries give the
  prime factorisation `fac` of `2 * q - 3`
  (primes by own trial-division test, soundness
  proved) from which `Nat.totient (2 * q - 3)`
  is computed and checked `+ 3 ≠ q`;
* criterion: `2 * q - 3` prime (for `3 ≤ q`)
  gives the conclusion;
* necessary conditions from equality
  `Nat.totient (2 * q - 3) + 3 = q`: `q` odd,
  `2 * Nat.totient (2 * q - 3) = (2 * q - 3) - 3`,
  `3 ≤ q`.

Prime `q > 5000` outside the criterion and
the full H1 are untouched. Explicitly
non-progress. Machinery adapted from own entry
oeis-a262982.R2.H2 (entry 297).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (24s,
checker-output-114.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion_prime/necessary_of_eq/
h1_subcase, [propext] table1_check, none
table1_cov.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 302 behind 301.
