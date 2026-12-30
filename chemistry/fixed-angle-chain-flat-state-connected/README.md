# fixed-angle-chain-flat-state-connected — non-progress subcases (entry 606)

Left to Solve chemistry iteration 16. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
every fixed-angle chain can move between any two of its flat shapes;
catalogue metadata: true when all angles are at least 90 degrees,
when all angles are equal and acute, for unit edges with all angles
in (60, 150) degrees, and when a planar monotone configuration
exists), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--15 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
three candidates were searched first and dropped as variant-crowded
(variant proof paths on upstream main by path metadata):
`fermionic-k-body-purity-slater-maximal`,
`exchange-only-lieb-oxford-constant`,
`overcharged-atoms-have-no-bound-state`. A fourth,
`helium-natural-occupation-numbers-never-zero`, hit a GitHub 403
rate limit on its all-of-GitHub/title issue searches (disclosure:
the search script still ran its repository and code queries for that
dropped candidate after the rate limit before the stop was
recognised, path/repo metadata only; it too had a variant proof
path). That search scope was then stopped — no further GitHub
queries this iteration — so for the chosen problem crowding is
**unverified**; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used.

Deep search (`fixedangle16b_search.py`; a first sampled-distance
version timed out at 280s with no output and was replaced):
unit-edge chains built from bond angles and dihedrals, flat states
as dihedral 0/pi sign patterns, validity by analytic
non-adjacent-segment distance > 0.05. Random acute bond angles:
n=7, 52/64 flat states valid; n=8, 112/128; n=9, 224/256; n=10,
324/512. Non-acute trial n=8: 128/128 valid and all 200 sampled
direct linear-dihedral paths collision-free, against 18--118 of
200 for the acute trials (sampled pairs only, so component counts
from them are not connectivity evidence). Equal-angle arc versus
zigzag end-to-end distances tabulated. No disconnected example and
no connectivity proof found.

Proved in `FixedAngleChainSubcases.lean`: planar unit directions
(norm, dot = cos of angle difference, reflection); turn angle
pi - phi, straight/folded/right cases, (60,150)-degree window as
turn window (pi/6, 2pi/3); acute bond angle gives negative turn
cosine, non-acute gives nonnegative; flat sign patterns number
2^m, mirror flip involution; displacement of unit edges at most
the edge count; two-edge squared distance 2 + 2 inner product,
straight 2, folded 0; zigzag and arc pair displacements; lifted
dihedral segment endpoints and continuity; equal-angle zigzag
advance 2 sin(phi/2); scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem16.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-three printed
theorems, `[propext, Quot.sound]` for `flip_flip`. Early runs
proof-script errors only (extra ring, cos bound form, missing
normed-space assumption), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main snapshot.
Entry 606 QUEUED behind 605, no posting/card attempted; nothing
upstream. Next entry 607.
