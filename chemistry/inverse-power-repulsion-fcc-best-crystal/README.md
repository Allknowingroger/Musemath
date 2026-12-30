# inverse-power-repulsion-fcc-best-crystal — non-progress subcases (entry 609)

Left to Solve chemistry iteration 19. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
atoms repelling by an inverse power law always prefer the fcc
crystal among all periodic configurations; catalogue metadata:
proved when the configuration is a lattice for every `s > 3`, and
for all periodic configurations when `s` is large enough without a
stated numerical threshold, with hcp always slightly higher in
numerical computations), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--18 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
three candidates were searched first and dropped as crowded --
`huckel-large-4k-annulenes-bond-alternation-stable` (proof path on
upstream main and an exact-ID review title claiming the conjecture
settled), `collapsing-walks-and-rings-same-free-energy` and
`ball-packing-average-coordination-upper-bound` (each an exact-ID
review title claiming the result; titles/paths only seen, nothing
read or used). A fourth candidate,
`knotted-polygon-growth-rate-equals-unknot`, had upstream exact-ID
0 exact matches before its all-of-GitHub exact-ID issue search hit
a GitHub 403 rate limit; that search scope was stopped -- no
further GitHub queries this iteration -- so for the chosen problem
**crowding is unverified**; Musemath-only regardless. No
bodies/code/diffs/handoffs read or used.

Deep search (`inversepower19_search.py`): per-particle lattice
sums `(1/2) sum |x|^-s` at unit density by direct summation to a
cutoff radius plus a continuum tail, for fcc, hcp, bcc, simple
cubic and diamond at `s = 4, 6, 9, 12, 20, 30`. Fcc was lowest of
the five at every exponent; at `s = 6` the values were fcc
3.61346596, hcp 3.61371185, bcc 3.63071625, sc 4.20094800,
diamond 6.06431419, and at `s = 12` fcc 1.51648502, hcp
1.51653672, bcc 1.60029555, sc 3.10107452. The hcp--fcc gap
shrank from 5.015e-4 at `s = 4` to 6.762e-9 at `s = 30`, while
the bcc--fcc gap grew. Nearest-neighbour distances at unit
density: fcc/hcp about 1.12246, bcc about 1.09112, sc 1. A cutoff
convergence check at `s = 6` (R = 4..14) moved the fcc value only
in the fifth decimal. No proof for periodic configurations and
no counterexample found; only five lattices were compared.

Proved in `InversePowerSubcases.lean`: pair energy
`(r^s)^-1` positive, antitone in distance, scaling
`pairEnergy s (lam*r) = pairEnergy s lam * pairEnergy s r`,
antitone in exponent at distances at least 1 and monotone in
exponent at distances at most 1; shell bound (m neighbours at
distance at least R contribute at most m times the pair energy at
R); first-shell contributions after halving (twelve neighbours
6, eight neighbours 4, six neighbours 3 times the pair energy)
and a twelve-versus-eight shell comparison; geometric tail bound
`sum_{k<n} q^k <= 1/(1-q)`; abstract minimiser shadows (attained
lower bound gives a global minimiser, subclass lower bound, equal
energy of two minimisers); cube root of 4 between 1.587 and
1.588, fcc squared nearest-neighbour distance `c^2/2 > 1.12^2`,
bcc squared nearest-neighbour distance `3*b^2/4 < 1.12^2` with
`b^3 = 2`; search-value orderings at s = 6 and s = 12 and the
shrinking hcp--fcc gap; tail antitonicity in the cutoff; density
compensation `lam^3 * (lam^-1)^3 = 1`; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem19.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-four
printed theorems. Early runs proof-script errors only (gcongr
side-goal forms, an implicit exponent in the shell comparison,
the geometric-sum fraction form), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path
from the main snapshot.
Entry 609 QUEUED behind 608, no posting/card attempted; nothing
upstream. Next entry 610.
