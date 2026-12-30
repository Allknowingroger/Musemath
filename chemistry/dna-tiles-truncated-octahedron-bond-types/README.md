# dna-tiles-truncated-octahedron-bond-types — non-progress subcases (entry 629)

Left to Solve chemistry iteration 39 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk returned
`steps_paused`): can 14 DNA bond types build a truncated
octahedron? That problem is untouched here: the posed
tile-assembly rules are not formalised, and nothing is proved
about whether 14 bond types suffice or are necessary under
those rules.

Scouting: desk batches a and b each returned two
`steps_paused` errors, no lease identifier saved, dealing
stopped under the two-consecutive-outage rule; no working
lease, PLAN/result notes, or release were possible. Chosen
from stored catalogue ID/title metadata, avoiding chem1–38
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: three candidates were searched first and dropped as
review-crowded on exact-ID review titles only
(`mueller-functional-diatomic-binding`,
`muller-functional-minimizer-density-positive`,
`orbital-phase-orthonormalisation-kinetic-bound`; titles only
seen, nothing read or used). For the chosen problem,
upstream exact-ID returned 1 result, 0 exact, then the
all-of-GitHub exact-ID search hit a GitHub 403 rate limit and
that search scope was stopped — no further GitHub queries
this iteration. Verdict: **crowding partly unverified**
(upstream exact-ID 0 exact; all-of-GitHub/title/repository/
code counts unverified, no proof-on-main check by path
metadata); Musemath-only regardless. No bodies/code/diffs/
handoffs read or used.

Deep search (`dnatiles39_search.py`, permutahedron model:
vertices are permutations of four elements, edges adjacent
swaps): V = 24, E = 36, every vertex degree 3, bipartite
parts 12 + 12 with every edge crossing, exactly 6 simple
4-cycles and 8 simple 6-cycles (the square and hexagonal
faces). Colouring edges by swap position gives a proper
3-edge-colouring with three classes of 12 edges and a single
unordered incident triple at every vertex — a graph shadow
only, showing the posed constraints must be stronger than
proper edge colouring. Simulated annealing over proper
colourings with at most 14 colours found 2 distinct incident
triples using 5 colours, not better than the swap-position
colouring. No construction or impossibility under the posed
rules was found.

Proved in `DnaTilesSubcases.lean`: counts and Euler forcing
F = 14 from V = 24, E = 36; handshake; face sides
6·4 + 8·6 = 72 = 2E; average degree 3; pigeonhole reuse
(36 edges over 14 types force some type used at least three
times), reuse excess 22, average use 18/7; proper colouring
needs at least 3 types; matching bound 12 and three-colour
tightness (each class exactly 12); 11 spare types over the
colouring bound; bipartite part counts; permutahedron
counts; tile triples C(14,3) = 364 and ordered triples 2184;
no triple-counting obstruction; face fractions and ratios;
matching capacity; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem39.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for seven printed
theorems, [propext, Quot.sound] for three, none for eleven.
Early run proof-script error only (deprecated push_neg and a
`< 3` versus `≤ 2` mismatch in the pigeonhole step), fixed
with no statement weakening, that run's sorryAx not claimed;
lake by elan path from the main snapshot.

Entry 629 QUEUED behind 628; no posting/card attempted,
nothing upstream. Next entry 630. Skip
dna-tiles-truncated-octahedron-bond-types as a fresh attempt
without a new tile-assembly construction or lower-bound
method under the posed rules.
