# e-track-number-planar — subcases (entry 418, non-progress)

Stated problem (CS, Lean-check): a k-track layout partitions
vertices into k ordered independent sets (tracks) so edges
between any two tracks do not cross. Determine the maximum
track number over planar graphs; known 8 ≤ max ≤ 180, an
answer is a planar graph needing at least 9 tracks or an
upper bound of 179. The Lean file uses its own explicit
definitions (vertices `Fin n`, adjacency a relation, layout =
track assignment plus position key injective on each track).
Not claimed as a proof of the posed target; planarity and
the 8..180 gap are untouched.

Genuine attempt (bounded, honest): field probes matrices/trees
matched nothing; 8 sequential desk scout batches a–h
(combinatorics, complexity, logic, quantum, approximation,
distributed, computability, small; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs23.log), 47 scout releases ok=True
(several held_elsewhere/nothing_matches/JSONDecodeError, no
lease), othersWorking 0, crowding unverified. Structural
candidates analysed/released, no claim: Gasca–Maeztu 7,
planar 3-edge-colouring, Legendre pair 115, Conforti–
Cornuéjols, track number planar, reachability in SC,
S-combinator word problem, positivity order 6, ATSP subtour,
telephone broadcast, Santa Claus LP gap, sandpile 2D,
CONGEST SSSP, LOCAL colouring, BB machines. Rest open
research/unformalized. Chosen e-track-number-planar, explicit
lease prefix 4d1c2b13, ID matched character-for-character,
othersWorking 0, points 0, crowding unverified,
PLAN #3089694, result note and working release recorded in
POSTING-cs23.md.

Search (side probes, not formalised; `track23_search.py`,
`track23_anneal.py`): exact track numbers by backtracking —
C₇ 3, K₅ 5, wheel on 9 vertices 4, octahedron 5, cube 4,
icosahedron 6, random stacked triangulations (planar
3-trees) on 10–14 vertices 5. Annealing found 6-track
layouts of random stacked triangulations up to 24 vertices
(best cost 1 at 30 vertices, k=6) and a 7-track layout at
30 vertices in one seed (best cost 1 in the other). No
planar graph needing 9 tracks and no general upper-bound
route was found.

Result — explicitly non-progress (`TrackSubcases.lean`):
- `layout_singleton`: every graph on n vertices has an
  n-track layout (singleton tracks);
- `proper_of_layout`: a layout is a proper colouring;
- `clique_le`: a clique forces track injectivity, hence
  at least n tracks;
- `complete_exact`: complete graph needs exactly n tracks;
- `layout_mono`: layouts restrict to subgraphs;
- `layout_edgeless`: edgeless graph has a 1-track layout;
- `main_subcase`: combined form.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs23.txt; early runs proof-script errors
only — id-equality cast forms and a Fin numeral annotation —
fixed, no statement change, those runs' sorryAx not
claimed), no sorry/admit/native_decide, no linter warnings
in the final run. Axioms [propext] layout_singleton/
layout_edgeless, none proper_of_layout/layout_mono,
[propext, Classical.choice, Quot.sound] clique_le/
complete_exact/main_subcase.

Entry 418 QUEUED behind 417, no posting/card attempted;
nothing upstream (no fork). Next entry 419. Usage ~79% at
dispatch, resets 29 Dec 17:16 GMT; end figure
parent-measured. Skip e-track-number-planar as fresh
attempt without new lower-bound construction / upper-bound
method.
