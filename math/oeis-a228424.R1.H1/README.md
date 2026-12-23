# oeis-a228424.R1.H1 — FULL proof

Stated H1: for naturals `k p` and integers
`u v`, if
`8p + 1 = 9^k * ((12u+1)^2 + 8(3v)^2)`,
then there are at least `k+1` distinct
naturals `x` with `p = x(x+1)/2 + y^2` for
some `y`.

Proved here **in full** (genuine progress
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer), in
`ℤ[√-2]`: put `α = (12u+1) + 6v√-2` and
`π = 1 + √-2`. For `j = 0, …, k`, the
elements `β_j = π^j π̄^(2k-j) α` all have
norm `8p+1`, odd real part and even
imaginary part, so each gives
`p = x_j(x_j+1)/2 + y_j^2`. The `x_j` are
distinct: equality of `|Re β_i|` and
`|Re β_j|` for `i < j ≤ k` would force
`β_i = ±β_j` or `±β̄_j`, but `β_i` has
exact `π`-adic valuation `i` (since
`α ≡ 1` modulo `π`, as
`(12u+1) - 6v ≡ 1 [MOD 3]`) while `β_j`
and `β̄_j` are divisible by `π^(i+1)`.

Genuine attempt: four sequential scout
batches a–d (stopped at batch d on finding
this tractable full target; cap was ~8).
Structural candidates analysed, no claim:
oeis-a327468.R1.H2.R1.H2 (batch a;
constructing `m` with two large prime
factors satisfying the divisibility
conditions resisted elementary
construction); mse-3202090.R2.H2 (batch a;
prime near `sqrt(p^(2s+1))`, no elementary
closure); oeis-a080262.R1.H2 (batch b;
perfect powers differing by 2,
Catalan/Pillai strength); oeis-a204904.R1.H2
(batch c; prime pair of difference `k`,
pigeonhole gives only a multiple of `k`).
The rest definition-opaque or
research/open.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (8s final,
checker-output-139.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings. Axioms:
h1 [propext, Classical.choice, Quot.sound].
Compile: first runs proof-script errors only
(`Zsqrtd` simp forms, `phi` modulo-3
arithmetic, dvd factorisation rewriting,
cast/membership forms), fixed, no statement
change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing
inadvertently seen. Nothing submitted
upstream (no fork; verified full proof held
in Musemath queue as entry 327 behind 326).
