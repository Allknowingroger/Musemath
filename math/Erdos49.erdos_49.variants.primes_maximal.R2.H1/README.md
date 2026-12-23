# Erdos49.erdos_49.variants.primes_maximal.R2.H1 — subcases (explicitly non-progress)

Stated H1: for prime `p`, there is a prime `q`
with `(p ^ 2).totient < q < p ^ 2`.
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer as a stored
fallback after the scout cap (four batches) was
reached with no easy candidate. Honestly
non-progress subcases:

* conclusion for every prime `p ≤ 1000`, by a
  1001-entry certificate table over `p = 0..1000`
  in eleven chunks of at most 100,
  kernel-checked validity and coverage (dummy
  entries certify `p < 2` or a proper divisor of
  `p`; witness entries give `q`); primality of
  `q` by an own trial-division test (divisors
  `2..1000`, soundness proved);
* criteria: `p ^ 2 - 1` prime, or `p ^ 2 - 2`
  prime (for `3 ≤ p`), gives the conclusion;
* necessary conditions: `p < q`, `q % p ≠ 0`,
  and `p = 2` or `q` odd.

Prime `p > 1000` outside the criteria and the
full H1 are untouched. Explicitly
non-progress. Definitions standard
(`Nat.Prime`, `Nat.totient`).
Trial-division machinery adapted from my own
earlier entry oeis-a387947.R2.H1.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (28s, checker-output-97.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth`/`maxHeartbeats` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_one/criterion_two/
necessary_of_witness/h1_subcase, none
table1_check/table1_cov.
Compile: first design (p ≤ 2000, sortedness by
decide) OOM/heartbeat-killed; bound and chunk
size cut to 1000/100 and sortedness proved by
lemma, then proof-script errors only, fixed,
no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 20). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 285 behind 284.
