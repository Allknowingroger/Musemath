# oeis-a065382.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated step: `∀ n : ℕ, 400 < n → ∃ p : ℕ,
Nat.Prime p ∧ n * (n + 1) / 2 < p ∧
p ≤ (n + 1) * (n + 2) / 2` (a prime strictly
between consecutive triangular numbers `T_n`
and `T_{n+1}`, the latter included).
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer (first easy
candidate in scout batch a, taken on its dealt
lease). Honestly non-progress subcases:

* conclusion for every `400 < n ≤ 2400`, by a
  2000-entry certificate table `(n, p, a, fac)`
  in eight chunks of 250, kernel-checked
  validity and coverage; `fac` is the
  factorisation of `p - 1` into primes `≤ 5000`
  (own trial-division test, soundness proved;
  witnesses chosen with `p - 1` 5000-smooth)
  and `a` is a Lucas witness checked by own
  binary modular exponentiation, soundness via
  Mathlib's `lucas_primality`;
* criteria: `T_{n+1}` prime, or `T_n + 1`
  prime, each give the conclusion;
* necessary conditions on any witness prime
  `p` (for `400 < n`): `p` is odd and
  `p ≤ T_n + (n + 1)`.

`n > 2400` outside the criteria and the full
stated step are untouched. Explicitly
non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (61s,
checker-output-111.txt in loop workspace;
representative first chunk probed first, 14s),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; one linter warning.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion_endpoint/criterion_succ/
necessary_of_witness/h2_subcase, [propext]
table1_check, none table1_cov.
Powmod/Lucas/trial-division machinery adapted
from my own earlier entry oeis-a065382.R1.H2
(entry 242), itself adapted from
oeis-a264904.R1.H2, disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 299 behind 298.
