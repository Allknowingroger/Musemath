# mse-1803721.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `1 < n`, `Odd n`, `¬ 9 ∣ n`,
`¬ IsPrimePow n`, and no prime `5 ≤ p < 128`
dividing `n`, one has `¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (cheapest tractable, modest scope).
Honestly non-progress subcases:

* the conclusion for every `n ≤ 2000` satisfying
  the hypotheses, by eight kernel-checked chunks
  of 250 values of an own binary-`powmod` checker
  (soundness proved): odd `n` with `9 ∤ n` and no
  prime factor in `[5, 128)` has
  `(3^n + 2^n + 1) % n^2 ≠ 0` for `4 ≤ n ≤ 2003`;
  `n = 3` is a prime power, excluded by hypothesis;
* a criterion: a prime `p ∣ n` with
  `(3^n + 2^n + 1) % p^2 ≠ 0` gives the conclusion;
* necessary conditions: every prime divisor of
  such an `n` is `3` or at least `128`.

`n > 2000` outside the criterion and the full H2
are untouched. Definitions are standard.
`powmod` machinery adapted from my own entry 213.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (final run 11s,
checker-output-65.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range/H2_subcase, [propext] criterion_prime,
[propext, Quot.sound] necessary_of_hyp, none
chunk1_check; one unused-variable linter warning.
Compile: first runs proof-script errors only
(decide extraction, mod identity, prime ≥ 5 step)
and one run interrupted by a service restart,
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 253 behind 252.
