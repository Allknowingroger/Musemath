# oeis-a343387.R1.H2.R1.H1.R1.H2 — non-progress subcases

Stated H2: for every `m > 500150`, there are
`x y z` with `0 < y`, `0 < z` and
`2x² + y²/4 + z⁴/16 = m` (natural division).

Proved here, explicitly **non-progress**
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer: the
conclusion for `500150 < m ≤ 502150`, by a
2000-entry witness table `(i, x, y, z)` in
eight chunks of 250, kernel-checked validity
and coverage; an even-witness criterion
(exact `m = 2x² + Y² + Z⁴` gives the
conclusion with `y = 2Y`, `z = 2Z`); and
necessary bounds `y² < 4(m+1)`,
`z⁴ < 16(m+1)` on any witness. The full H2
is untouched.

Genuine attempt: eight sequential scout
batches a–h. Structural candidates analysed
and searched, no elementary full proof, no
claim: Erdos307 reciprocal prime sums
(product 1; no reciprocal pair among subset
sums of size ≤7 from primes ≤47 or size ≤5
from primes <300, greedy prime-Egyptian
expansions did not terminate; note
#3027066); oeis-a215926 almost-perfect even
case (`1 + σ₁(k) = 2k` forces `k` a power of
two — the open almost-perfect problem);
Erdos366 weaker consecutive 3-full numbers
(no pair `n, n+1` both 3-full for
`n < 2000000`). The rest definition-opaque
or research/open.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (15s,
checker-output-135.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, no linter
warnings. Axioms: finite_range/h2_subcase
[propext, Quot.sound], criterion_even
[propext, Classical.choice, Quot.sound],
necessary_of_witness [propext, Quot.sound],
table1_check [propext], table1_cov none.
Compile: first runs proof-script errors only
(set_option/namespace form, membership
omega, tactic-block parsing), fixed, no
statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 5).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing
inadvertently seen. Nothing submitted
upstream (no fork); queued in Musemath as
entry 323 behind 322.
