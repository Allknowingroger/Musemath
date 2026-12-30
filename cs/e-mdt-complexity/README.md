# e-mdt-complexity — non-progress subcases (entry 475)

Own explicit definitions, explicitly non-progress; whether
deciding if a planar point set has a triangulation of
dilation at most δ is NP-hard or polynomial is untouched.
No hardness proof and no polynomial algorithm is given
here, and triangulations (planarity, maximality) are not
formalised.

Proved: every walk's cost is at least the direct distance
(triangle inequality), so dilation at least 1 is forced
for any pair at positive distance, and for the whole set
as soon as one such pair exists; a single edge is a walk
of cost its length; walks concatenate with costs adding;
adding edges preserves walks (dilation monotone under edge
addition); a complete edge relation realises dilation
exactly 1 pair by pair; scaling all distances scales walk
costs.

Side probes (not formalised): Delaunay triangulations of
random point sets (60 trials each) had mean dilation
1.235 / 1.280 / 1.315 / 1.350 at n = 10 / 20 / 40 / 80
(max ≤ 1.405), greedy triangulations 1.289 / 1.352 /
1.404 / 1.460, while minimum spanning trees had mean
dilation 2.841 / 4.601 / 7.728 / 14.346. Structured sets:
circle-20 Delaunay 1.425, 6×6 grid 1.414, two clusters
1.340. Exact enumeration of all triangulations of convex
n-gons, n ≤ 11 (Catalan counts), gave optimal dilation
1.4142 / 1.2361 / 1.3660 / 1.3351 / 1.4142 / 1.3473 /
1.3968 / 1.3770 for n = 4..11, fan optimal or near it.
Disclosure: a first convex enumeration omitted boundary
edges (fan beat the reported optimum, exposing the bug)
and was discarded and replaced. No hardness reduction
and no polynomial algorithm was found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all nine
printed theorems. Early runs proof-script errors only
(induction hypothesis form in walk_trans, rewrite
orientation in walk_smul/add_assoc), fixed with no
statement change; those runs' sorryAx not claimed; lake
by elan path.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/title/repositories, code 10 hits
path/repo (dossier/data/catalogue/atlas mirrors and one
other problem's statement path), no proofs/ path —
non-duplicate, not crowded by exact search. No
bodies/code/diffs read. Musemath-only, nothing upstream.
