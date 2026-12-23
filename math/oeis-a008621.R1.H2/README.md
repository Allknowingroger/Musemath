# oeis-a008621.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `300 < n`, there is a prime
strictly between `n * (n - 1)` and `n ^ 2`, and a
prime strictly between `n ^ 2` and `n * (n + 1)`.
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `300 < n ≤ 500`, by a
  200-entry witness table `(n, p, q)` over
  `n = 301..500` in eight chunks of at most 25,
  kernel-checked validity and coverage; primality
  by own trial-division test (divisors `2..501`,
  soundness proved);
* criteria: `n ^ 2 - 1` and `n ^ 2 + 1` prime, or
  `n ^ 2 - 2` and `n ^ 2 + 2` prime (for `3 ≤ n`);
* necessary: any witness pair are both odd and
  differ by at least `2`.

`n > 500` outside the criteria and full H2
untouched. Definitions standard (`Nat.Prime`).
Trial-division machinery adapted from my own
earlier entry oeis-a257230.R1.H1.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m49s, checker-output-85.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed; no linter warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/H2_subcase,
[propext, Quot.sound] criteria, [propext]
table1_check, none table1_cov. Compile: larger
designs (n≤1000 chunks of 250/50, n≤600) were
OOM-killed or too slow and the bound was reduced
to 500 in chunks of 25; then proof-script errors
in criteria/necessary lemmas only, fixed after a
standalone test, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 17). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 273 behind 272.
