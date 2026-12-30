# ball-packing-average-coordination-above-12-6129 — non-progress subcases (entry 647)

Left to Solve chemistry iteration 57 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): pack spheres of any sizes
with more than 12.6129 contacts per sphere on average. No such
packing is constructed or ruled out here; the exact posed
definition of average coordination (finite, periodic, or density
limit) is unpinned. This is a File entry whose checker is not
ready, so it cannot be settled on the desk; a verified Lean
subcase is not a settlement, and "proof accepted · statement
being verified" elsewhere is not settled chemistry.

Scouting: desk batch a returned two `steps_paused` errors, no
lease identifier saved (`leaseschem57.log`), dealing stopped
under the two-consecutive-outage rule, no explicit-lease probe
spent; no working lease, PLAN/result notes, or release were
possible. Two candidates were dropped on GitHub metadata only:
`fullerene-patch-real-boundary-polynomially-many` (exact proof
path on upstream main by code-search path metadata) and
`dna-tiles-truncated-octahedron-biminimal-pot` (exact-ID open
review title claiming it was already settled; title only seen).
Chosen instead from stored catalogue ID/title metadata,
avoiding chem1-56 done/dropped problems. Disclosure: a
catalogue `known` field seen in an earlier iteration contains
an explicit degree-4 formula for a sibling entry; it was not
used or copied, and `known` fields were not printed in this
iteration.

GitHub search of all of GitHub, exact ID/title, metadata only
(programmatically filtered): upstream exact-ID 1 returned, 0
exact title; repositories 0; code search 5 hits, path/repo
only, none exact, no `proofs/` path. The all-of-GitHub
exact-ID and exact-title issue searches returned a GitHub 403
rate limit, so that search scope was stopped and crowding is
**partly unverified** (all-of-GitHub/title counts unverified);
the repository/code queries in the same script ran after the
rate limit before it was recognised, disclosed. Musemath-only
regardless. No bodies/code/diffs/handoffs read or used.

Deep search (`ballpack57_search.py`, `ballpack57b_search.py`,
`ballpack57c_search.py`): analytic families all average at
most 12 — FCC equal spheres 12; FCC plus octahedral-hole
smalls degrees 18/6, average exactly 12 (verified in a 2x2x2
periodic cell, 64 spheres); simple-cubic checkerboard radii
`1/√2`, `1-1/√2` degrees 18/6, average exactly 12 (verified
4x4x4 periodic); FCC plus tetrahedral smalls 28/3; FCC plus
both hole types 10; two-radius BCC 11; diamond 10;
alternating-layer HCP 9; Apollonian limit 8. Random periodic
polydisperse optimisation and annealing around the FCC+octa
construction stayed below 12 (best annealed average about
11.2 at loose contact tolerance, with small overlaps). A first
compression search left overlaps at nominal packing fraction
0.722 and was discarded as a packing claim. No packing above
12.6129 and no impossibility proof found.

Proved subcases, explicitly non-progress
(`BallPackingCoordinationSubcases.lean`): target between 12
and 13; average-degree cap 12 when every degree is at most 12;
beating the target forces a sphere with at least 13 contacts
and contact count above `6.30645 * n`; two-class 18/6 average
exactly 12; family averages 28/3, 10, 11, 10, 9 and the
Apollonian 8 shadow; octahedral/tetrahedral hole radius ratios
`√2-1`, `√(3/2)-1` with bounds; checkerboard axial/diagonal
tangency and small-radius positivity; BCC tangency; low-degree
fraction bound `f < 0.448925` and half-low cap; excess
arithmetic; search scale; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem57.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-six
printed theorems. Early runs proof-script errors only
(negation form, a natural-number decimal cast, `field_simp`
and decimal-division goals), fixed with no statement
weakening, those runs' sorryAx not claimed.

Queue: entry 647 behind 646. Skip
`ball-packing-average-coordination-above-12-6129` henceforth
without the exact posed definition or a new construction /
upper-bound method. Next entry 648.
