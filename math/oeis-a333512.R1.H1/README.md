# oeis-a333512.R1.H1 — subcases (explicitly non-progress)

Stated H1: for prime `n`, `2 ≤ b`, `5 ≤ d`, `d`
odd, if `n` has exactly `d` digits in each of
the bases `b, b+1, b+2, b+3`, then `n` is not
palindromic in all four bases.

Explicitly **non-progress subcases** (bounded
audit: no elementary full proof), chosen under
the user's 2026-12-23 easy-problem steer:
conclusion for every prime `n ≤ 5000` by a
5000-entry certificate table `(n, t)` over
`n = 1..5000` in twenty chunks of 250,
kernel-checked validity and coverage (`t = 0`
prime by own trial division, divisors `2..71`,
plus kernel-checked palindrome check over bases
`2..8`, odd `d ∈ {5,7,9,11,13}`; otherwise `t`
a proper divisor, `t = 1` for `n = 1`). Criterion:
one base non-palindromic. Necessary bounds
`b^4 ≤ n`, `2^(d-1) ≤ n`, `16 ≤ n`. `n > 5000`
outside the criterion and full H1 untouched.
Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (about 61s,
checker-output-82.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_not_pal/necessary_bounds/
h1_subcase/table1_check, none table1_cov;
maxRecDepth and decide+kernel disclosed.
Compile: proof-script errors only (Bool
not/all extraction, odd-case omega, deprecated
names), one run interrupted by service restart;
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 19). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 270 behind 269.
