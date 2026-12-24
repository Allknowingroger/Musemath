# e-queue-number-planar — subcases (entry 417, non-progress)

Stated problem (CS, Lean-check): queue number of a graph is
the least k such that vertices can be linearly ordered and
edges split into k sets, none containing two strictly nested
edges. Determine the maximum over planar graphs; known
4 ≤ max ≤ 33, target an upper bound below 33. The Lean file
uses its own explicit definitions (vertices ordered 0..n-1,
edges pairs (a,b), a<b). Not claimed as a proof of the posed
target; planarity and the bound 33 are untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (scheduling, graphs, words, automata, codes,
geometry, learning, algorithms; Lean-check; packing/matching
field probes matched nothing), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs22.log), 49 scout releases ok=True (several
held_elsewhere/nothing_matches/JSONDecodeError, no lease;
batch c interrupted by a service restart after deal 6, saved
leases extracted and released ok=True), othersWorking 0,
crowding unverified. Structural candidates analysed/released,
no claim: best-fit random order, online makespan, ATSP
subtour, queue/track number planar, Erdos girth, planar
3-edge-colouring, one-relation monoid, conjunctive complement,
discounted-sum automata, type-II code 72, polyomino tiling,
disk-graph clique, Condorcet dimension, exact matching,
splay split. Rest open research/unformalized or prior dead
ends incl. shannon. Chosen e-queue-number-planar, explicit
lease prefix 5f4c00cd, ID matched character-for-character,
othersWorking 0, points 65, crowding unverified,
PLAN #3089177, result #3089353, working lease released
ok=True (50 releases ok=True total).

Search (side probe, not formalised; `queue22_search.py`):
exact queue numbers over all vertex orders by nesting-graph
colouring — octahedron 2, cube 2, wheel on 7 vertices 2,
K5 2, K6 3; Petersen identity order 2. No route to a general
planar bound was found.

Result — explicitly non-progress (`QueueSubcases.lean`):
- `queueAssign_half`: every graph on n ordered vertices has
  a queue layout with n/2 queues, edge (a,b) assigned to
  queue min a (n-1-b) (nested edges get strictly larger
  minima);
- `nested_ne_of_queueAssign`: strictly nested edges lie in
  distinct queues;
- `nestedMatching_le`: a nested matching of k edges
  (i, 2k-1-i) forces any layout to use at least k queues;
- `main_subcase`: combined form.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs22.txt; early runs proof-script errors
only — beta-reduction for omega, missing vertex bounds,
unused-variable/simp warnings — fixed, no statement change,
those runs' sorryAx not claimed; one invocation failed
before checking, lake not on PATH), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext, Quot.sound] queueAssign_half, none
nested_ne_of_queueAssign, [propext, Classical.choice,
Quot.sound] nestedMatching_le/main_subcase.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 65. Handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork). Entry 417, CS
iteration 22, QUEUED behind 416. Usage ~79% at dispatch,
resets 29 Dec 17:16 GMT; end figure to be measured by
parent.
