# mse-4571438.R1.H2 — subcases (explicitly non-progress)

Stated H2: for prime `q` with `30000 < q`, there
exist odd primes `p₁, p₂` with
`q = 3 * (p₁ - 1) + p₂`.

Explicitly **non-progress subcases** (bounded
audit: no elementary full proof), chosen under
the user's 2026-12-23 easy-problem steer:
conclusion for every prime `30000 < q ≤ 35000`
by a 5000-entry certificate table `(q, p₁, d)`
over `q = 30001..35000` in twenty chunks of 250,
kernel-checked validity and coverage (`d = 0`
genuine witness, `p₁ ≤ 67`; otherwise `d` a
proper divisor certifying `q` composite;
primality by own trial division, divisors
`2..200`). Criteria: `q - 6` prime (`p₁ = 3`),
`q - 12` prime (`p₁ = 5`). Necessary:
`p₂ < q`, `3 ∣ q - p₂`, `3 * (p₁ - 1) ≤ q - 3`.
`q > 35000` outside criteria and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (about 57s,
checker-output-81.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), no linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criteria/h2_subcase,
[propext, Quot.sound] necessary_of_witness,
none table1_check/table1_cov; maxRecDepth and
decide+kernel disclosed. Compile: proof-script
errors only first run, fixed; no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 20). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 269 behind 268.
