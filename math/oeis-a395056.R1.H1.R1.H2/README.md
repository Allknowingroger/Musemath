# oeis-a395056.R1.H1.R1.H2 — subcases (entry 652, non-progress)

Stated step H2: for every prime `p` with
`8 <= 2*p <= 4000000000000000000`, there exist
primes `q != r` with `q + r = 2*p`.

Maths iteration 216 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a dealt 7 step
problems, all definition-opaque or
research/open (sumset oeis-a394957.R1.H2,
Erdos367 step, Euclid-prime infinitude,
arctan-sum step, BPP subset NP, Erdos86
hypercube step, Erdos564 Ramsey step); all 7
scout leases released ok=True. Batch b then
returned `steps_paused` on two consecutive
deals, so dealing stopped for this iteration
and no working lease or notes were taken. The
chosen problem comes from stored scout
metadata (cancelled iteration 213 batch b
deal 7, othersWorking 0, points 7), ID matched
character-for-character.
For the chosen step: this is Goldbach-strength
(distinct primes summing to `2*p`). Witness
search outside Lean finds distinct prime pairs
for every prime `p <= 1000000` (78496 primes,
no failure); the least witness `q = 3` works
for only 15538 of them (first failures at
`p = 19, 29, 47, 59, 61`), and the largest
minimal `q` in that range is 601 (at
`p = 538711`), so no fixed small prime or
elementary parametric family closes it, and no
Mathlib Goldbach route was found here.

Result — explicitly non-progress
(`OeisA395056H2Subcases.lean`):
- conclusion for `2000 < p <= 4000` (prime or
  not) by a 2000-entry witness table `(p,q,r)`,
  eight chunks of 250, kernel-checked validity
  and coverage, primality by own trial-division
  test (divisors `2..90`, soundness proved),
  max `q = 173`, max `r = 7993`;
- criterion from a prime `q != p` with
  `2*p - q` prime;
- necessary bounds: `q, r < 2*p`, `q != p`,
  `r != p`, one of `q, r` below `p` and the
  other above `p`.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(84s, `checker-output-216.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel disclosed,
no linter warnings.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/necessary_of_witness/
h2_subcase, [propext, Quot.sound] criterion,
none table1_check/table1_cov.

Crowding (all-of-GitHub search 2026-12-30,
exact ID/title across PRs/issues/repos/code
path, metadata only, filtered programmatically,
no bodies/fragments read): exact
oeis-a395056.R1.H1.R1.H2 — no exact-title
match (exact query returned 8 closed
child/sibling PRs whose titles extend the ID,
including #351504 `...R1.H2.R1.H1` and
#379526 `...R1.H2.R1.H2.R1.H1`, titles only
seen, not used) and no exact code path
(`proofs/oeis-a395056.R1.H1.R1.H2.lean` absent
from code-path metadata; exact code search
returned 3 paths including a child reduction
path and a dossier path, paths only),
non-duplicate at exact level. Variant
oeis-a395056 is crowded: 17 title matches,
all closed PRs in lefttosolve2/open-math-agents
including sibling/reduction steps, titles only
seen; code-path metadata (24 paths) shows
child/sibling proof and reduction paths on
upstream main including
`proofs/oeis-a395056.R1.H1.R1.H2.R1.H1.lean`
and `reductions/oeis-a395056.R1.H1.R1.H2.R1.lean`,
paths only, no bodies read. Repository search
for the variant returned 0 matches.
Handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork/gh).
Entry 652 QUEUED behind 649-651 (head 648
posted), not posted. Usage 81% at dispatch
(resets 5 Jan 18:18 GMT, stop >=88%); end
figure to be measured by parent.
