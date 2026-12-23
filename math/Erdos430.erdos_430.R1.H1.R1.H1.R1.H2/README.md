# Erdos430.erdos_430.R1.H1.R1.H1.R1.H2 — FULL proof

Stated H2: eventually in `c`, for every
`D ≤ 2c`, `√D + 2 + √c / 32 ≤ 2√c`, and every
`d` with `√D < d ≤ √D + 2 + 2(√c / 32)`
satisfies `5d ≤ c` and `2d² < 2D + c`
(natural square roots and division).

Proved in full, elementarily, under the
user's 2026-12-23 "Try harder to genuinely
solve the problem" steer. For `c ≥ 10000`,
`s = √c ≥ 100`, `t = √D`: `t² ≤ D ≤ 2c <
2(s+1)²` gives `2t ≤ 3s`; the first
inequality and `5d ≤ c` follow by linear
arithmetic with `32(s/32) ≤ s` and
`100s ≤ s² ≤ c`; and `8d ≤ 8t + s` gives
`64d² ≤ (8t+s)² ≤ 64D + 25s²`, hence
`2d² < 2D + c`.

Genuine attempt: eight scout batches;
oeis-a057368 prime values of `n² + b²`
searched for primes `5000 < n < 30000`,
`n % 8 = 5` (all with witness, worst first
even `b = 82` at `n = 13597`, no elementary
proof, note #3026623); Erdos287
unit-fraction step (hypotheses first hold at
`e = 8`, no elementary denominator argument,
note #3026624); the rest definition-opaque
or research-level.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (12s,
checker-output-134.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings. Axioms:
h2 [propext, Classical.choice, Quot.sound].
Compile: representative draft compiled first
run (58s incl. import load, one push_neg
deprecation warning, replaced); final file
12s, no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 8).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 322 behind 321.
