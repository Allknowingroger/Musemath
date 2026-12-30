# rock-salt-densest-packing-of-two-sphere-sizes — non-progress subcases (entry 603)

Left to Solve chemistry iteration 13. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
the rock-salt structure is the densest packing of spheres of radii
1 and sqrt(2) - 1; catalogue known: lower bound
(5/3 - sqrt(2))pi approx 0.7931 from rock salt, upper bound
0.812542027810834...), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--12 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 12 hits, path/repo only, exact-ID paths
being the upstream statement path, a variant reduction path
`reductions/rock-salt-densest-packing-of-two-sphere-sizes.R1.lean`
and a dossier mirror, no `proofs/` path. Verdict: **variant-crowded
at reduction level, no exact-ID issue, no proof on main by path
metadata**; Musemath-only regardless. No bodies/code/diffs/handoffs
read or used, no rate limit hit.

Deep search (`rocksalt13_search.py`, `rocksalt13b_search.py`):
rock-salt density 0.793105 with large--small and large--large
contacts both exact; caesium-chloride type 0.560810, zincblende
0.515137, fluorite 0.549317, equal spheres pi/sqrt(18) = 0.740480;
rock-salt density over radius ratios in [0,1] is maximised at
sqrt(2) - 1. Periodic simulated annealing with 4 + 4 spheres
reached nominal densities 0.7964--0.7968 only with small residual
overlaps (max overlap about 0.004) near the rock-salt cell, and
0.651 in other trials; disclosure: a first annealing probe started
in too small a box, never removed its overlaps, and was discarded
and replaced. No denser valid packing and no upper bound found.

Proved in `RockSaltSubcases.lean`: sqrt(2) bounds; small radius
positive, below 1/2, 1 + rad = sqrt(2), rad^2 + 2 rad = 1,
rad^3 = 5 sqrt(2) - 7; sphere volume positive and cubic scaling;
exact rock-salt density (5/3 - sqrt(2))pi, between 0.79 and the
catalogue upper bound 0.812542027810834; contact distances
(large--small and large--large exact, small--small slack);
caesium-chloride density pi(5 sqrt(2) - 6)/6, strictly below
rock salt; equal-sphere density pi/sqrt(18) strictly below rock
salt; density at most 1 and scale invariant; cell density
antitone in cell side; separation shadow; contact counting;
(1+s^3)/(1+s)^3 antitone on [0,1] by exact factorisation;
rock-salt density over radius ratios in [0,1] maximised at
sqrt(2) - 1 with value (5/3 - sqrt(2))pi; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem13.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-four
printed theorems. Early runs proof-script errors only (pi bound
lemma names, density algebra, div lemma name, tactic sequencing),
fixed with no statement weakening, those runs' sorryAx not claimed;
lake by elan path from the main snapshot.
Entry 603 QUEUED behind 602, no posting/card attempted; nothing
upstream. Next entry 604.
