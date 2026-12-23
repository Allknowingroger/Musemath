# oeis-a257230.R1.H1 — subcases (explicitly non-progress)

Stated H1: `12 ≤ k` implies primes `p q` with
`p < k^2 < q` and `q - p < k`. Bounded audit
found no elementary full proof (prime-gap
strength). Chosen under the user's 2026-12-23
easy-problem steer. Honestly non-progress
subcases:

* conclusion for every `12 ≤ k ≤ 500`, by a
  489-entry certificate table `(k, p, q)` over
  `k = 12..500` in two chunks of at most 250,
  kernel-checked validity and coverage; primality
  by own trial-division test (divisors `2..501`,
  soundness proved);
* criteria `k^2 - 1, k^2 + 1` prime (`3 ≤ k`) and
  `k^2 - 2, k^2 + 2` prime (`5 ≤ k`);
* necessary: `p, q` odd, `2 ≤ q - p`,
  `k^2 - k < p`.

`k > 500` outside criteria and full H1
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m45s, checker-output-70.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed. Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion_one/criterion_two/
necessary_of_witness/H1_subcase, [propext]
table1_check, none table1_cov. Compile:
k<=1000 design OOM-killed, reduced to k<=500;
then proof-script errors only, fixed, no
statement change. Trial-division machinery adapted
from my own earlier entry oeis-a219026.R1.H1.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 17). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 258 behind 257.
