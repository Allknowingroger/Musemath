# UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1 — subcases (explicitly non-progress)

Stated H1: for `129 <= m`, `m % 4 = 1`, if no
`n` has `n^2 <= (m-1)^3` and proper divisors
summing to `m`, then `m = 1 + p + q` for primes
`p < q`.

Explicitly **non-progress subcases** (bounded
audit: Goldbach-type, no elementary full proof),
chosen under the user's 2026-12-23 easy-problem
steer: conclusion for `129 <= m <= 5128`,
`m % 4 = 1` (untouchable hypothesis not needed)
by a 5000-entry witness table `(m, p)` over
`m = 129..5128` in twenty chunks of 250,
kernel-checked validity and coverage; other
residues dummy entries, genuine witnesses
`p <= 79`, primality by own trial-division test
(divisors `2..100`, soundness proved). Criteria:
`m - 3` prime `> 2` (`p = 2`), or `m - 4` prime
`> 3` (`p = 3`). Necessary: `2p + 1 < m` and
`(p + q) % 4 = 0`. `m > 5128` outside criteria
and full H1 untouched. Definitions standard
(`Nat.Prime`); trial-division machinery adapted
from my own earlier entry oeis-a047949.R3.H3.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (35s,
checker-output-78.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), `maxRecDepth` and `decide +kernel`
disclosed, no linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_two/necessary_of_witness/
h1_subcase, none table1_check/table1_cov.
Compile: first run proof-script errors only
(missing range bound in conclusion lemma,
last-chunk dispatch), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 17). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 266 behind 265.
