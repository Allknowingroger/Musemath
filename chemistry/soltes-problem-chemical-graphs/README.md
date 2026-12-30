# soltes-problem-chemical-graphs — non-progress subcases (entry 595)

Left to Solve chemistry iteration 5. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (is the
11-cycle the only graph whose Wiener index is unchanged by deleting
any single vertex? catalogue known: the 11-cycle, Wiener index 165,
is the only known example of any degree), which is untouched.
Distances are modelled abstractly; transmission is total distance
from a vertex, twice the Wiener index is the sum of transmissions,
and the deletion defect is detour excess minus transmission.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–4 done/dropped
problems. Three crowded candidates were dropped on search metadata
only: `randic-index-average-distance`,
`mostar-index-odd-value-infinitely-often` and
`ten-equal-spheres-at-most-25-contacts`, each with an exact-ID
open review title claiming the problem was already proved/settled;
titles only seen, nothing read or used.

GitHub search of all of GitHub, exact ID/title, metadata only, for
the chosen problem: upstream exact-ID 0, repositories 0; code
search 5 hits, path/repo only, none with the exact ID in path or
repository, so no `proofs/` path by that metadata. The
all-of-GitHub exact-ID and exact-title issue searches hit a GitHub
403 rate limit and that search scope was stopped there (the search
script still ran the repository and code queries afterwards;
disclosed), so crowding is **partly unverified**: no exact-ID
issue and no proof on main by the metadata obtained, but the
all-GitHub/title issue counts are unverified. Musemath-only
regardless. No bodies/code/diffs/handoffs read or used beyond the
disclosed dropped-candidate review titles.

Deep search (`soltes5_search.py`): deletion defects
`W(G−v) − W(G)` for cycles C9–C13 were −6, −5, 0, +4, +13
(C11 Wiener index 165, defect 0 at every vertex); complete graph
K8 defect −7; Petersen −12; hypercubes Q3/Q4 −12/−32; grids and
circulants all negative. Exhaustive check of all graphs on
n = 3, 4, 5, 6 vertices whose every vertex deletion stays
connected (1, 10, 238, 11368 graphs) found no vertex with zero
defect at all. Random graphs (300 trials each, n = 10–16) had
best maximum absolute defect 16–36. No new Šoltés graph and no
classification found.

Proved in `SoltesSubcases.lean`: transmission bounds and
positivity; twice the Wiener index as a double sum, symmetric in
the summation order, at least `n * (n − 1)` when distinct vertices
are at distance at least one; the defect identity (defect zero
iff detour excess equals transmission), negative defect when the
excess is zero and transmission positive, positive defect when
excess exceeds transmission, and nonnegativity of summed detour
excess; odd-cycle Wiener formula equalling the deleted-path
formula exactly at length 11 (both 165); even cycles never
equalling the deleted path; complete graphs dropping by exactly
`n − 1` under deletion; constant-transmission (vertex-transitive
shadow) twice-Wiener formula; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem5.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for fifteen printed
theorems, [propext, Quot.sound] for the two defect sign theorems,
[propext] for `scale_window`. Early runs proof-script errors only
(unused section variables, card-of-difference form, unknown
`le_or_lt` name, absolute-value square bounds), fixed with no
statement weakening, those runs' sorryAx not claimed; lake by
elan path from the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
