# oeis-a308376.R2.H1 — subcases (explicitly non-progress)

Stated H1: for prime `p` outside `{2,5,7,11,43,79}`,
if there are no positive `a b` with `a + b = p`,
`IsSquare ((a : ZMod p)^2 - 4)`, `IsSquare a` and
`IsSquare b`, then there are `1 <= k, m <= p - 1`
with `k * m = 1 [MOD p]` and `IsSquare (k + m)`.

Explicitly **non-progress subcases** (bounded
audit: no elementary full proof), chosen under
the user's 2026-12-23 easy-problem steer: the
conclusion, without needing the non-existence
hypothesis, for every prime `p <= 5000` outside
the excluded set, by a 4999-entry certificate
table `(n, k, m, r, d)` over `n = 2..5000` in
twenty chunks of at most 250, kernel-checked
validity and coverage (genuine entries carry
`k * m % n = 1`, `k + m = r * r`, primality by
own trial division divisors `2..71`; dummy
entries certify exclusion or a proper divisor).
Criteria: `k = 2` when `(p + 5) / 2` is a square;
`k = m = p - 1` when `2 * (p - 1)` is a square.
Necessary: `4 <= k + m <= 2 * (p - 1)`.
Primes `p > 5000` outside the criteria and full
H1 untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (about 30s,
checker-output-80.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), no linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h1_subcase,
[propext, Quot.sound] criterion_two/criterion_self,
none table1_check/table1_cov; maxRecDepth and
decide+kernel disclosed. Compile: proof-script
errors only in criteria/necessary lemmas, fixed;
no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 268 behind 267.
