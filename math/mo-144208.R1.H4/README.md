# mo-144208.R1.H4 — subcases (explicitly non-progress)

Stated H4: for `0 < a`, `2 ≤ b`, `a * b < c`,
`5 ≤ n`, if `(∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b =
∑ k ∈ Finset.Icc 1 n, k ^ c` then
`(a, b, c) = (1, 2, 3)`. Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer (scout cap ~4
strict reached with no easy candidate; stored
fallback from scout batch a, taken on its dealt
lease).
Honestly non-progress subcases:

* conclusion for `5 ≤ n ≤ 30`, `1 ≤ a ≤ 5`,
  `2 ≤ b ≤ 5` (so `a*b < c ≤ a*b + b` by the
  necessary bound), by a 2600-entry
  modulus-certificate table over the encoded
  tuples `(n, a, b, c)` in eleven chunks of at
  most 250, kernel-checked validity and
  coverage; non-exception tuples are excluded
  by a prime modulus at most 23;
* identity family: `(1, 2, 3)` satisfies the
  equality for every `n`;
* necessary bound: equality with `5 ≤ n`
  forces `c ≤ b * (a + 1)`.

Larger `n`, `a` or `b` and full H4 are
untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (51s, checker-output-107.txt
in loop workspace; representative chunk probed
first, 9s), no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; two linter
warnings. Axioms [propext, Classical.choice,
Quot.sound] finite_range/criterion_identity/
necessary/h4_subcase, none
table1_check/table1_cov.
Compile: first runs proof-script errors only
(powMod congruence form, dummy-case omega,
single_le_sum elaboration, encoding bound
j ≤ 4 requiring 2600 entries), fixed, no
statement change; final 51s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 15). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 295 behind 294.
