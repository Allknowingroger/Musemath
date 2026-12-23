# oeis-a087952.R1.H2 — subcases (explicitly non-progress)

Stated step: `∀ n : ℕ, 250 < n → 1 < n →
∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧
p < 2 * n ^ 2`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch b,
taken on its dealt lease). Honestly
non-progress subcases:

* conclusion for every `250 < n ≤ 750`, by a
  500-entry certificate table `(n, p, a, fac)`
  in two chunks of 250, kernel-checked validity
  and coverage; `fac` factorisation of `p - 1`
  into primes `≤ 5000` (own trial-division,
  soundness proved), `a ≤ 46` Lucas witness by
  own powmod, Mathlib `lucas_primality`;
* criteria: `n * (n + 1) + 1` prime, or
  `2 * n ^ 2 - n + 1` prime (for `2 ≤ n`);
* necessary: witness `p` odd, `p = k * n + 1`
  with `n ≤ k < 2 * n`.

`n > 750` outside criteria and full H2
untouched. Explicitly non-progress.
Machinery adapted from own entry
oeis-a065382.R1.H2.R1.H2 (entry 299).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (22s,
checker-output-113.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; three linter
warnings. Axioms [propext, Classical.choice,
Quot.sound] finite_range/criterion_low/
criterion_high/necessary_of_witness/h2_subcase,
[propext] table1_check, none table1_cov.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 16).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 301 behind 300.
