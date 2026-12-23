# oeis-a081515.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `220 < n`, there exists a prime
`q` with `n*(n+1)/2 <= q <= n*(n+1)/2 + n/4`.

Explicitly **non-progress subcases** (bounded
audit: prime-gap strength, no elementary full
proof), chosen under the user's 2026-12-23
easy-problem steer: conclusion for
`220 < n <= 5000` by a 4780-entry Lucas-certificate
table `(n, q, a, fac)` in twenty chunks of at most
250, kernel-checked validity and coverage; prime
factors of `q-1` (all `<= 5000`) by own
trial-division test (soundness proved), `q` by
Lucas witness via own binary powmod and Mathlib
`lucas_primality`. Criteria: either endpoint
prime. Necessary: witness `q` odd and
`4*q <= 2*n*(n+1) + n`. `n > 5000` outside the
criteria and full H2 untouched. Definitions
standard (`Nat.Prime`); powmod/Lucas machinery
adapted from my own earlier entries
oeis-a264904.R1.H2 and oeis-a219923.R1.H2.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m29s,
checker-output-76.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), `maxRecDepth` and `decide +kernel`
disclosed, one linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/H2_subcase,
[propext] criterion_lower/table1_check, none
table1_cov. Compile: first runs proof-script
errors only (obtain pattern nesting, div bound),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 264 behind 263.
