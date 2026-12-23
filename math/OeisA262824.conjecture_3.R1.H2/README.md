# OeisA262824.conjecture_3.R1.H2 — non-progress subcases

Stated H2: for every `n > 4999`, there are
`w x y z` with
`n = w² + x³ + 2y³ + 3z⁴`.

Proved here, explicitly **non-progress**
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer: the
conclusion for `4999 < n ≤ 6999`, by a
2000-entry witness table `(i, w, x, y, z)` in
eight chunks of 250, kernel-checked validity
and coverage; a square criterion; and
necessary bounds `w² ≤ n`, `x³ ≤ n`,
`2y³ ≤ n`, `3z⁴ ≤ n` on any witness. The
full H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h. Structural candidates analysed
and searched, no elementary full proof, no
claim: Erdos683 binomial prime divisor
(Sylvester-type prime divisor `> k` does not
give the required fixed-exponent bound);
oeis-a066023 algebraic step (hypotheses do
not close elementarily); Erdos727 factorial
divisibility (valuation search `n < 500`,
`k = 4,5,6`, best minimum valuation
difference `-1`, no construction);
oeis-a227760 / oeis-a246914 sigma equations
(no counterexamples searched, composite
`n ≤ 50000` / prime `p < 100000`, no
elementary proof); oeis-a387947 prime-pair
divisibility (holds for odd `m < 2000` under
its premise, prime-pair construction hard).
The rest definition-opaque or research/open.
One bounded search script was killed
incomplete (too-slow design) and replaced by
a bounded version, disclosed.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (64s,
checker-output-137.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, no linter
warnings. Axioms: finite_range/
necessary_of_witness/h2_subcase
[propext, Quot.sound], criterion_square/
table1_check [propext], table1_cov none.
Compiled first run, no statement change.
Machinery adapted from own entry
oeis-a160325.R1.H2.R1.H2 (entry 324).

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 29).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing
inadvertently seen. Nothing submitted
upstream (no fork); queued in Musemath as
entry 325 behind 324.
