# Erdos307.erdos_307.R2.H1.R1.H1 — FULL proof

Stated H1: for coprime naturals `a b` with
`0 < b ≤ a`, `1 < l`,
`a² + b² < l(ab)`, `bc + ad = a² + b²`, and
`(l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c)`,
one has `c = b`.

Proved here **in full** (genuine progress
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer),
elementarily: if `c < b`, coprimality forces
`a ∣ b - c`, hence `a = b = 1` and `c = 0`,
contradicting `l > 1` dividing `a` or `b`.
Otherwise `c = b + at` and `d + bt = a`; for
`t > 0` the size hypothesis gives
`bt ≤ a < lb`, so `t < l`, while the
divisibility hypothesis and coprimality give
`l ∣ t`, a contradiction. Hence `t = 0` and
`c = b`.

Genuine attempt: seven sequential scout
batches a–g (stopped at batch g on finding
this tractable full target; cap was ~8).
Structural candidates analysed/searched, no
claim: oeis-a336701 sigma equation
`σ₁(k) ≠ 4k+3` for even `k` (no example
even `k < 2000000`; writing `k = 2^a m`,
`m` odd, reduces to
`(2^(a+1)-1)(σ₁(m)-2m) = 2m+3` with `m` an
odd abundant square, no elementary
contradiction found); PartitionParity
polynomial step (Taylor-expansion
construction identified, formalisation
heavy). The rest definition-opaque or
research/open.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (6s final,
checker-output-138.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings. Axioms:
h1 [propext, Classical.choice, Quot.sound].
Compile: first runs proof-script errors only
(`dvd_sub'` name, deprecated `push_neg`),
fixed, no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 12).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing
inadvertently seen. Nothing submitted
upstream (no fork; verified full proof held
in Musemath queue as entry 326 behind 325).
