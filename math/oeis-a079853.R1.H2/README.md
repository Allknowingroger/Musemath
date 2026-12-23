# oeis-a079853.R1.H2 — subcases (explicitly non-progress)

Stated step: `∀ p : ℕ, Nat.Prime p → 2 < p →
Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] →
p % 8 = 3`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch a,
taken on its dealt lease). Honestly
non-progress subcases:

* conclusion for every prime `p ≤ 2000`, by a
  2001-entry certificate table `(n, d)` over
  `n = 0..2000` in nine chunks of at most 250,
  kernel-checked validity and coverage:
  composite `n` with `n % 8 ≠ 3` carry a proper
  divisor `d`, and prime `n` with `n % 8 ≠ 3`
  are certified by an own factorial-modulo
  checker (soundness proved) showing
  `Nat.factorial (n - 2) % n^2 ≠ 1`;
* examples: `p = 3, 11, 107` do satisfy the
  hypothesis (and are `≡ 3 [MOD 8]`), so the
  subcase is non-vacuous;
* necessary conditions: any prime `p > 2`
  satisfying the hypothesis is odd and
  satisfies `Nat.factorial (p - 1) ≡ p - 1
  [MOD p ^ 2]`.

Primes `p > 2000` and the full H2 are untouched.
Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (23s,
checker-output-112.txt in loop workspace;
representative worst chunk probed first, 9s),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; one linter warning.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_hyp/h2_subcase,
[propext] examples/table1_check, none
table1_cov.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 16).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 300 behind 299.
