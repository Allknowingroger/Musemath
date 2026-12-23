# mo-331984.R2.H2 — subcases (explicitly non-progress)

Stated H2: for `16384 ≤ idx`, primes `q < p`,
`3 ≤ q`, with `q + p = 8 + 2 * idx`.

Explicitly **non-progress subcases** (bounded
audit: Goldbach-like, no elementary full proof),
chosen under the user's 2026-12-23 easy-problem
steer: conclusion for `16384 ≤ idx ≤ 21383` by
a 5000-entry witness table `(idx, q)`, `q ≤ 173`,
twenty chunks of 250, kernel-checked validity
and coverage, own trial division (divisors
`2..223`, soundness proved). Criteria `q = 3` /
`q = 5`. Necessary: `q`, `p` odd,
`q < idx + 4 < p`. `idx > 21383` outside
criteria and full H2 untouched. Definitions
standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (4m15s,
checker-output-83.txt), no
`sorry`/`admit`/`native_decide` (comment only),
no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_three/h2_subcase,
[propext, Quot.sound] necessary_of_witness,
none table1_check/table1_cov; maxRecDepth and
decide+kernel disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 271 behind 270.
