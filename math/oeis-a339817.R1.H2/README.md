# oeis-a339817.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `n > 1` that is not prime
and is squarefree, and every `y`,
`y * Nat.totient n ≠ n - 1`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `1 < n ≤ 5000` under the
  stated hypotheses, by a 4999-entry certificate
  table `(n, tag, p)` in twenty chunks of at most
  250, kernel-checked validity and coverage.
  Tag 0 certifies `n` prime (own trial-division
  test, soundness proved); tag 1 certifies `n`
  not squarefree (`p * p ∣ n`, `p > 1`); tag 2
  gives a prime divisor `p` of `n` with
  `(n - 1) % (p - 1) ≠ 0`, so `p - 1 ∣ totient n`
  (squarefreeness gives `p ∤ n / p`) cannot divide
  `n - 1`; tag 3 is one of the five Carmichael
  exceptions `561, 1105, 1729, 2465, 2821` at or
  below 5000 where every prime divisor passes the
  tag-2 test, handled by direct totient values;
* prime case: `1 * totient p = p - 1`;
* necessary conditions: any equality
  `y * totient n = n - 1` with `n > 1` has
  `0 < y`, and for composite `n > 1`,
  `totient n < n - 1`, so such a `y` exceeds 1.

`n > 5000` and the full H2 are untouched.
Definitions standard. Trial-division machinery
adapted from my own earlier entry
oeis-a008621.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m15s, checker-output-90.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`, raised
`maxHeartbeats`/`maxRecDepth` and `decide +kernel`
disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/prime_case/necessary_of_eq/H2_subcase,
[propext, Quot.sound] table1_check, none
table1_cov. Compile: first runs proof-script
errors only (combined-table simp/rw heartbeat
timeouts, substitution forms, exception-list
simp), fixed by direct kernel decide for the
combined table, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 278 behind 277.
