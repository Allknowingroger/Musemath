# clar-covering-polynomial-unimodal — non-progress subcases (entry 596)

Left to Solve chemistry iteration 6. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (do Clar
covers of a benzenoid always rise and then fall in number, by the
number of aromatic sextet hexagons? catalogue known: conjectured
1996; stronger log-concavity false, with a reported 52-hexagon
system having c(H,27) = 1, c(H,26) ≤ 201, c(H,25) ≥ 57957;
unimodality proved when no vertex lies in three hexagons), which is
untouched. A Clar cover is modelled abstractly as disjoint sextet
hexagons (6 vertices) and matching edges (2 vertices) covering all
vertices.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–5 done/dropped
problems. One crowded candidate was dropped on search metadata
only: `benzenoid-zero-flux-minimises-huckel-energy`, with a variant
proof path on upstream main by path metadata; nothing read or used.

GitHub search of all of GitHub, exact ID/title, metadata only, for
the chosen problem: upstream exact-ID 0 exact (12 non-matching
tokenised results counted only), all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 5 hits, path/repo only,
none with the exact ID in path or repository, so no `proofs/` path
by that metadata. Verdict: **non-duplicate, not crowded by exact
search**, no proof on main by path metadata. Musemath-only
regardless. No bodies/code/diffs/handoffs read or used. No rate
limit hit.

Deep search (`clar6_search.py`, exact Clar-cover enumeration by
memoised exact cover): benzene c = [2,1], naphthalene [3,2],
linear acenes up to 10 hexagons c = [m+1, m], phenacenes up to 10
hexagons (c = [144,420,474,256,65,6] at 10), hexagonal disks of
7/19/37 hexagons (37-hexagon disk c rising to 5,198,238 at k = 3
then falling), 300 random polyhexes of 4–9 hexagons and 40 of 12
hexagons — every sequence unimodal and log-concave in these
trials, no counterexample found. Disclosure: a first enumeration
run had a vertex-identification bug (fused systems collapsed) and
was discarded and replaced by the exact-coordinate version above.

Proved in `ClarSubcases.lean`: the counting identity
6|S| + 2|M| = |V| for a Clar cover; even order; sextet bound
|S| ≤ |V|/6 and the support bound (no cover with 6k > |V| sextets);
matching count identity; sextet/matching counts bounded by the
available hexagons/edges; pairwise disjointness of sextets, of
matching edges, and between them; every vertex covered; sequence
shadows — constant and antitone sequences unimodal, rise-then-zero
unimodal, support vanishing past n/6, log-concavity propagating
descent and ascent, total bound from a uniform bound, and the
catalogue numbers violating log-concavity (201² = 40401 < 57957);
scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem6.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for nineteen printed
theorems, [propext, Quot.sound] for two sequence lemmas, none for
the two constant/antitone unimodality lemmas. Early runs
proof-script errors only (PairwiseDisjoint coercion form, sum
rewrite forms, deprecated push_neg), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
