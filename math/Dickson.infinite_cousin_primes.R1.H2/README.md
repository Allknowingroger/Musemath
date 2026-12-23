# Dickson.infinite_cousin_primes.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `N`, there is `k` with
`N ≤ k`, `1 ≤ k`, and both `6 * k + 1` and
`6 * k + 5` prime. Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `N ≤ 2000`, by a
  2001-entry witness table `(N, k)` over
  `N = 0..2000` in nine chunks of at most
  250, kernel-checked validity and coverage;
  witnesses `k ≤ 2001`, primality by own
  trial-division test (divisors `2..200`,
  soundness proved);
* criteria: `6 * N + 1` and `6 * N + 5` prime
  (witness `k = N`, for `1 ≤ N`), or the same
  at `N + 1` (witness `k = N + 1`);
* necessary: any witness pair are both odd,
  differ by `4`, and are `1` and `2` mod `3`
  respectively.

`N > 2000` outside the criteria and full H2
untouched. Definitions standard (`Nat.Prime`).
Trial-division machinery adapted from my own
earlier entry oeis-a047949.R3.H3.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m25s, checker-output-86.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxRecDepth` raised and `decide +kernel`
disclosed; no linter warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/h2_subcase, [propext] criterion_self,
[propext, Quot.sound] necessary_of_witness, none
table1_check/table1_cov. Compile: N≤5000 design
killed after >4 minutes as too slow, bound reduced
to 2000; one proof-script error (trial-division
range bound), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 46). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 274 behind 273.
