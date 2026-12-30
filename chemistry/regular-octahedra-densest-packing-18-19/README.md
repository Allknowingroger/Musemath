# regular-octahedra-densest-packing-18-19 — non-progress subcases (entry 602)

Left to Solve chemistry iteration 12. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
18/19 is the greatest density of a packing of regular octahedra;
catalogue known: 18/19 is reached by a lattice packing and is
optimal among lattice packings by Minkowski; arbitrary orientations
remain open), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--11 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 exact (15 non-matching tokenised results counted
only), all-of-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 12 hits, path/repo only, exact-ID paths being the
upstream statement path, a variant reduction path
`reductions/regular-octahedra-densest-packing-18-19.R1.lean` and a
dossier mirror, no `proofs/` path. Verdict: **variant-crowded at
reduction level, no exact-ID issue, no proof on main by path
metadata**; Musemath-only regardless. Dropped crowded candidates on
metadata only: `hp-unique-fold-every-length` (exact-ID review title
claiming a new proof; title only seen),
`fullerene-saturation-number-constant` (proof path on upstream
main, exact-ID review title). A later candidate search
(`cubic-eight-circulant-nut-graph`) hit a GitHub 403 rate limit and
that search scope was stopped with no further GitHub queries;
disclosure: the search script still ran its repository and code
queries for that dropped candidate after the rate limit before the
stop was recognised, path/repo metadata only. No
bodies/code/diffs/handoffs read or used.

Deep search (`octa12b_search.py`): Monte Carlo volume of the unit
octahedron 1.32774 against exact 4/3; random lattice bases (exact
shortest-vector check in the l1 gauge over a coefficient box from
the inverse basis) best density 0.789627, hill-climbing to
0.929485, below but near 18/19 = 0.947368; cubic lattice spacing 2
density 1/6. Disclosure: a first probe (`octa12_search.py`) used a
too-small coefficient range, hid short lattice vectors and
returned spurious densities far above 1; it was discarded and
replaced. No packing denser than 18/19 and no upper bound found.

Proved in `OctaPackingSubcases.lean`: l1 gauge nonnegative, zero
only at the origin, symmetric, subadditive, homogeneous, unit ball
midpoint-convex; six vertices on the gauge unit sphere; adjacent
vertices at squared distance 2 and opposite at 4 (regular);
octahedron volume formula positive, edge sqrt(2) volume exactly
4/3, cubic scaling; separation shadow (a common interior point
forces centre gauge distance below 2) and coordinate separation
criterion; density at most 1 under volume additivity and scale
invariant; lattice density (4/3)/(38/27) = 18/19 exactly, antitone
in cell determinant; cubic density 1/6; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem12.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty printed
theorems. Early runs proof-script errors only (abs_add_le name,
midpoint division form, unused ring, unannotated numeral in scale
arithmetic), fixed with no statement weakening, those runs'
sorryAx not claimed; lake by elan path from the main snapshot.
Entry 602 QUEUED behind 601, no posting/card attempted; nothing
upstream. Next entry 603.
