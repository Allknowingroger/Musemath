# oeis-a160325.R1.H2.R1.H2 — non-progress subcases

Stated H2: for every `n > 350`, there are
`t j k` with
`t(t+1)/2 + (2j)² + k(3k-1)/2 = n`
(natural division/subtraction).

Proved here, explicitly **non-progress**
under the user's 2026-12-23 "Try harder to
genuinely solve the problem" steer: the
conclusion for `350 < n ≤ 2350`, by a
2000-entry witness table `(i, t, j, k)` in
eight chunks of 250, kernel-checked validity
and coverage; an exact criterion
(`2n = t(t+1) + 2(2j)² + k(3k-1)` gives the
conclusion, triangular/pentagonal values
being even); and necessary bounds
`t² < 2n+2`, `(2j)² ≤ n`,
`k(3k-1) < 2n+2` on any witness. The full
H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h. Structural candidates analysed
and searched, no elementary full proof, no
claim: OeisA232616.conjecture_3.R1.H1
(`x^n + n = z²`, odd `n > 1`; no solutions
searched, `n = 3` Mordell-type);
Erdos1108 factorial-sum squares finiteness
(small solutions with restricted low part
exist, e.g. `1! + 7! = 71²`, no elementary
finiteness argument found);
Mersenne.squarefree_mersenne_of_prime step
(`p % 8 = 7`, `p² ∤ 2^q - 1`; no
counterexample for `p < 200000`, lifting
obstruction is Wieferich-type);
oeis-a174326 (`3^(2^k) + 2^(2^k)` composite
for even `k ≥ 18`; prime divisors are
`1 mod 2^(k+1)`, no covering/Aurifeuillean
factorisation found). The rest
definition-opaque or research/open.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (13s,
checker-output-136.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, no linter
warnings. Axioms: finite_range/
necessary_of_witness/h2_subcase
[propext, Quot.sound], criterion_exact
[propext, Classical.choice, Quot.sound],
table1_check [propext], table1_cov none.
Compile: first runs proof-script errors only
(evenness witnesses, bound lemmas), fixed,
no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 7).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing
inadvertently seen. Nothing submitted
upstream (no fork); queued in Musemath as
entry 324 behind 323.
