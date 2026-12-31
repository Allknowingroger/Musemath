# PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.H2 — subcases (entry 650, non-progress)

Stated step H2: for every `N > 344017`, there
exist `a ≤ b ≤ c ≤ d` with
`a*(a+1)*(a+2) + b*(b+1)*(b+2) + c*(c+1)*(c+2)
  + d*(d+1)*(d+2) = 6*N`
(`N` a sum of four tetrahedral numbers).

Maths iteration 214 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. The desk returned `steps_paused` on two
consecutive deals, so dealing stopped for this
iteration; no leases were taken or released and
no working lease or notes were taken. The chosen
problem comes from stored scout metadata
(cancelled iteration 213 batch e deal 2,
othersWorking 0, points 8), ID matched
character-for-character. A different variant,
`PollocksConjecture.pollock_tetrahedral.R2.H2`,
was assessed not taken in iteration 35
(tetrahedral opaque then); this variant's
statement is explicit.
Structural candidates analysed/searched, no claim:
- oeis-a286885.R1.H2.R1.H2 — ternary form
  `x^2+3y^2+54z^2=6n+1`, no genus proof here.
- oeis-a395056.R1.H1.R1.H2 — Goldbach form
  `q+r=2p`, holds p<=20000 searched, no proof.
- mo-17058.R2.H2 — choose-equals-factorial
  classification, prime-gap case open here.
- oeis-a133832.R1.H2 / oeis-a249902.R1.H2 —
  prime-value forms, no construction.
- oeis-a074777.R1.H1.R1.H2 — sigma/totient
  implication: hypothesis
  `2*sigma(phi(core)) < core` had no instance
  for core < 200000 searched
  (`2*sigma(phi(n)) >= n` held there, equality
  at n = 2, 6, 30), but no formal proof of that
  inequality was found here, so no claim.
- oeis-a191363.R1.H2.R1.H2 — sigma equation,
  no constructed instance found in bounded
  search, no proof.
Rest definition-opaque or research/open
(Collatz step oeis-a002450.R1.H2, BSD,
Poincare, Tverberg in stored batches).
For the chosen step: `x=a+1` etc. gives
`sum (x_i^3 - x_i) = 6*N`, a cubic Waring-type
problem; witness search outside Lean covers
every `344018 <= N <= 364017`, the three-equal
family only 229 of those 20000 values and the
two-equal family 9543, and greedy largest-
tetrahedral descent leaves a remainder that
need not be three tetrahedral numbers. No
construction for arbitrary `N` was found.

Result — explicitly non-progress
(`PollockSalzerLevineH2Subcases.lean`):
- conclusion for `344017 < N <= 346017` by a
  2000-entry witness table `(N,a,b,c,d)`, eight
  chunks of 250, kernel-checked validity and
  coverage, max `d = 126`;
- cube reformulation `cube_form`;
- equal-summand family `family`;
- necessary bounds on any witness.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(39s final, `checker-output-214.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel disclosed,
no linter warnings in final run. Earlier compile
runs had proof-script errors only (decide
projection in `of_table`, coverage bound in
`finite_range`), fixed with no statement change;
those runs' sorryAx not claimed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/cube_form/
necessary_of_witness/h2_subcase, [propext]
family, none table1_check/table1_cov.

Crowding (all-of-GitHub search 2026-12-30,
exact ID/title across PRs/issues/repos/code
path, metadata only, filtered programmatically,
no bodies/fragments read): exact
PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.H2
— 0 exact-title matches, no exact code-path
match (code-exact total 0), non-duplicate at
exact level; a closed child-step PR #357820
(title `...R1.H2.R1.H2.R1.H2.R1.H1`) and a
closed batch PR #220029 including a sibling
were returned by the exact query, titles only
seen, not used. Variant
PollocksConjecture.pollock_tetrahedral.salzer_levine
is crowded: open sibling PRs including #211402
(`...R1.H2.R1.H1`) and #371584 (batch including
`...R1.H2.R3`), titles only seen, not used;
code-path metadata shows sibling/child proof
and reduction paths on upstream main including
`proofs/PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.H2.R1.H1.lean`
(child step) and
`reductions/PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.lean`,
paths only, no bodies read. Repository search
for the variant returned 0 matches.
Handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork/gh).
Entry 650 QUEUED behind 649 (head 648 posted),
not posted. Usage 80% at dispatch (resets
5 Jan 18:18 GMT, stop >=88%); end figure to be
measured by parent.
