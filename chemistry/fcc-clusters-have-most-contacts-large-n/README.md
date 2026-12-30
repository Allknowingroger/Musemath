# fcc-clusters-have-most-contacts-large-n — non-progress subcases (entry 608)

Left to Solve chemistry iteration 18. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
for all large `n` the most contacts among `n` equal spheres are
attained by a subset of the fcc crystal; catalogue metadata:
`c_A(n) = 6n - (1+o(1)) * 6 * 2^(1/3) * n^(2/3)` with deficit
coefficient about `7.559`, an fcc upper-bound coefficient `5.345`,
while for unrestricted packings only a deficit above
`0.926 * n^(2/3)` is known, and fcc is optimal among lattices for
every `n`), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--17 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
two candidates were searched first and dropped as crowded --
`randic-energy-trees-sun` and
`bipartite-degree-four-median-eigenvalues-near-sqrt-two`, each with
an exact-ID upstream review title claiming the problem already
proved/disproved in full (titles only seen, nothing read or used).
The chosen problem's search then completed before any rate limit:
upstream exact-ID 0, all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 12 hits, path/repo only, exact-ID
paths being the upstream statement path, a variant reduction path
`reductions/fcc-clusters-have-most-contacts-large-n.R1.lean` on
upstream main, and a dossier mirror, no `proofs/` path. Verdict:
**variant-crowded at reduction level, no exact-ID issue, no proof
on main by path metadata**; Musemath-only regardless. A later
candidate, `truncated-octahedron-clusters-most-contacts`, hit a
GitHub 403 rate limit on its all-of-GitHub exact-ID issue search
and that search scope was stopped -- no further GitHub queries
this iteration. No bodies/code/diffs/handoffs read or used.

Deep search (`fcc18_search.py`, `fcc18b_search.py`): fcc lattice
subsets (integer triples of even coordinate sum, twelve neighbour
steps) by greedy growth plus swap annealing, three restarts each,
gave heuristic contact counts 36, 60, 144, 220, 336, 434, 667,
938, 1452 at `n = 13, 19, 38, 55, 79, 100, 147, 200, 300`, with
deficit ratios `(6n - c) / n^(2/3)` between 7.43 and 7.78, near
the catalogue coefficient 7.559. Exact shapes: cuboctahedral
shells `n = 13, 55, 147` have 36, 216, 660 contacts (below the
heuristic 220 and 667 at `n = 55, 147`), the octahedral shape
`n = 19` has 60, and cube cuts `n = 63, 171, 365` have 240, 756,
1728. The same heuristic on hcp lattice subsets gave 36, 60, 141,
218, 333, 433, 664 at `n = 13, 19, 38, 55, 79, 100, 147`, at or
below the fcc values throughout. The icosahedron's
circumradius/edge ratio is about 0.951 < 1, so a central sphere
and all twelve shell spheres cannot pairwise touch exactly. No
proof for large `n` and no counterexample found; heuristic counts
are not claimed optimal.

Proved in `FccClusterSubcases.lean`: the twelve neighbour steps
(distinct, squared norm 2, exactly one zero coordinate, coordinates
in `{-1, 0, 1}`, closed under negation, coordinate sums in
`{-2, 0, 2}`); neighbour steps preserve even-sum parity; no
even-sum integer vector has squared norm 1; contacts at most `6n`
under the assumed degree bound 12, deficit nonnegative, twice the
deficit equals total missing degree, average degree at most 12;
general degree bound `2c <= K n` with simple-cubic (`c <= 3n`),
bcc (`c <= 4n`) and no-interior (`2c <= 11n`) cases; adding a
sphere with `k` contacts changes the deficit by exactly `6 - k`
(interior `-6`, six contacts unchanged, surface increases it);
fcc deficit at least the unrestricted deficit with equality iff
fcc attains the optimum; cube root of 2 between 1.259 and 1.26,
so the fcc coefficient `6 * 2^(1/3)` lies between 7.554 and 7.56;
catalogue coefficient comparisons; deficit lower bound as
contacts upper bound; golden-ratio bounds, `phi^2 = phi + 1`, and
icosahedral radius squared `1 + phi^2 < 4`; exact-shape and
search-value arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem18.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-one printed
theorems, `[propext, Quot.sound]` for two, `[propext]` for four,
none for five. Early runs proof-script errors only (parity
witness form, cast-sum lemma name, multiplication commutativity,
deprecated `push_neg`, decimal/natural-division forms in the
coefficient window), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main
snapshot.
Entry 608 QUEUED behind 607, no posting/card attempted; nothing
upstream. Next entry 609.
