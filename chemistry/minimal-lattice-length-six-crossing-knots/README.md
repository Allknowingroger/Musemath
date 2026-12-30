# minimal-lattice-length-six-crossing-knots — non-progress subcases (entry 594)

Left to Solve chemistry iteration 4. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (do the three
six-crossing knots need 40 steps on the cubic lattice? catalogue
known: each has a polygon of length 40, so the minimum is at most
40; exact minima 24, 30, 34, 36 for `3_1`, `4_1`, `5_1`, `5_2`),
which is untouched. A polygon is modelled by its list of step
vectors in `Fin 3 → ℤ`, each a unit step, summing to zero
coordinatewise; no knot type is identified.

Desk outage (unparseable deals, batches a and b, two consecutive
each; a first scout attempt was also interrupted by a service
restart with no lease saved) meant no working lease, PLAN/result
notes, or release were possible; the problem was chosen from stored
catalogue ID/title/known metadata, avoiding the chem1–3 done/dropped
problems. Three crowded candidates were dropped on search metadata
only: `beltway-ring-distances-polynomial-time` and
`chemical-graph-minimum-wiener-index-four-regular` (variant proof
paths on upstream main), and
`shortest-double-stranded-dna-all-kmers-even` (exact-ID review title
and variant proof paths); titles/paths only seen, nothing read or
used.

GitHub search of all of GitHub, exact ID/title, metadata only, for
the chosen problem: upstream exact-ID 0 exact (12 non-matching
counted only), repositories 0; code search 11 hits, path/repo only
(upstream statement path and dossier mirror), no `proofs/` path.
The all-of-GitHub exact-ID and exact-title issue searches hit a
GitHub 403 rate limit and that search scope was stopped there, so
crowding is **partly unverified**: no exact-ID issue and no proof on
main by the metadata obtained, but the all-GitHub/title issue counts
are unverified. Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, nothing inadvertently seen beyond the
disclosed dropped-candidate titles/paths.

Deep search (`latticeknot4_search.py`,
`latticeknot4b_search.py`): exact enumeration of rooted directed
self-avoiding polygons with first step `+x` gave counts 4, 44, 552,
8040, 127016 at lengths 4, 6, 8, 10, 12. Random self-avoiding
polygons of lengths 24–38 (12 each) had minimum projection crossing
count over 25 random directions at most 3, mean about 0.8–1.3;
pivot moves from rectangles of lengths 32–38 (245–281 accepted
pivots) likewise stayed at minimum projection crossings 0–2, far
from a six-crossing shadow. Disclosures: enumeration at lengths 18
and 14 was too slow and was killed, then bounded to 12; a first
pivot run had wrong rectangle lengths and was fixed. No polygon
below 40 identified as a six-crossing knot, and no lower bound
found.

Proved in `LatticeKnotSubcases.lean`: unit-step coordinates lie in
`{-1, 0, 1}` with absolute value at most 1; the coordinate sum of a
unit step is `±1`; a closed walk has even length, never odd length,
and length at least 4 once at least 3; positive and negative steps
along each axis are equal in number, so the steps along any axis
are even in number and at most the length; reflection (negating
every step) and reversal preserve closedness; axis displacement is
bounded by the number of steps; ordered segment pairs number at
most `n ^ 2`; scale arithmetic (even lengths below 40 top out at
38, known minima 24/30/34/36 even, `38 * 35 / 2 = 665`);
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem4.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for nineteen printed
theorems and [propext] for `axis_count_le_length`. Early runs: a
first compile timed out at 100 seconds with no errors shown and was
rerun; then proof-script errors only (abs/omega forms, sum
interchange induction, ZMod cast lemma name, countP and composition
forms, `abs_add_le` name), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
