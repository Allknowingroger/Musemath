# parallel-tetrahedra-densest-packing-18-49 — non-progress subcases (entry 598)

Left to Solve chemistry iteration 8. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (how densely
can parallel regular tetrahedra be packed? catalogue known:
18/49 ≤ δ(T) ≤ 0.367565074, the lower bound being the best lattice
packing; earlier upper bounds 0.3840610… then 0.3745…; for the
cuboctahedron the current upper bound is 0.918912684 against
45/49 = 0.918367…), which is untouched. The shadow tetrahedron is
the regular tetrahedron inscribed in the unit cube, edge √2,
volume 1/3, with difference-body gauge
max |xᵢ|, (|x|+|y|+|z|)/2.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–7 done/dropped
problems. Crowded candidate dropped on search metadata only:
`lennard-jones-cluster-minimal-pair-distance` (variant proof paths
on upstream main by path metadata). Nothing was read or used from
it.

GitHub search of all of GitHub, exact ID/title, metadata only, for
the chosen problem: upstream exact-ID 0 exact (22 non-matching
tokenised results counted only), all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 11 hits, path/repo
only, exact-ID paths being the upstream statement path and a
dossier mirror, so no `proofs/` path by that metadata. Verdict:
**non-duplicate, not crowded by exact search, no proof on main by
path metadata**; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`tetra8b_search.py`): cube-inscribed tetrahedron
edges all √2, volume 1/3, vertex-difference gauge at most 1,
difference-body volume Monte Carlo 6.665 against exact 20/3.
Lattice packings in the gauge shadow: cubic lattice density
exactly 1/3, bcc-like 0.281250, and a conditioned random local
search over lattice bases (singular values bounded, coefficients
−3..3) reached density 0.362305, below but near 18/49 = 0.367347
(cell determinant 49/54 ≈ 0.9074 needed). Random sequential
adsorption in periodic boxes reached only about 0.148–0.156.
Bound window gap 2.181e-4, relative 5.938e-4. Disclosures: a
first probe (`tetra8_search.py`) timed out at 240s with no output
and was replaced; intermediate lattice searches returned spurious
densities above the catalogue upper bound because degenerate bases
hid short lattice vectors outside the enumerated coefficient
range, and were discarded. No improved bound in either direction
found.

Proved in `TetraPackingSubcases.lean`: all six edges of the
cube-inscribed tetrahedron have squared length 2; centroid is the
cube centre at squared distance 3/4 from every vertex; regular
tetrahedron volume a³/(6√2) positive, cubic scaling, and 1/3 at
edge √2; difference-body gauge nonnegative, symmetric,
subadditive and homogeneous, so its unit ball is midpoint-convex;
vertex differences have gauge at most 1; coordinate separation
≥ 1 or ℓ¹ separation ≥ 2 prevents overlap in the shadow; density
at most 1 under volume additivity and scale invariant; lattice
density (1/3)/(49/54) = 18/49 and antitone in cell determinant;
catalogue and cuboctahedron bound arithmetic; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem8.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twenty-two printed
theorems. Early runs proof-script errors only (sqrt power rewrite,
noncomputable definitions, max-mul lemma direction, real casts in
bound arithmetic, field_simp residue), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
