# oeis-a047949.R3.H3 — subcases (explicitly non-progress)

Stated H3: for odd `n` with `20000 < n`
(and `2 <= n`), there exists `m <= n` with
`n - m` and `n + m` both prime.

Explicitly **non-progress subcases** (bounded
audit: symmetric prime-pair strength, no
elementary full proof), chosen under the user's
2026-12-23 easy-problem steer: conclusion for
odd `20000 < n <= 25000` by a 5000-entry witness
table `(n, m)` over `n = 20001..25000` in twenty
chunks of 250, kernel-checked validity and
coverage; even `n` dummy entries excluded by
hypothesis, genuine witnesses `m <= 432`,
primality by own trial-division test (divisors
`2..200`, soundness proved). Criteria:
`n - 6, n + 6` prime, or `n - 12, n + 12` prime.
Necessary: `m <= n - 2` and
`Even m or n - m = 2`. `n > 25000` outside the
criteria and full H3 untouched. Definitions
standard (`Nat.Prime`); trial-division machinery
adapted from my own earlier entry
oeis-a078611.R2.H1.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (3m30s,
checker-output-77.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), `maxRecDepth` and `decide +kernel`
disclosed, two linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/H3_subcase, [propext, Quot.sound]
criteria/necessary_of_witness, none
table1_check/table1_cov. Compile: first run
prime-bound proof-script error (witness bound
not in certificate), fixed by adding `m <= 500`
to the checker, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 265 behind 264.
