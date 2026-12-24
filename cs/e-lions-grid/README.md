# e-lions-grid — subcases (entry 412, non-progress)

Stated problem (CS, Lean-check): lions move on the vertices of
the n × n grid graph; initially every vertex is contaminated
except those with lions; each round every lion moves to an
adjacent vertex (or stays); a vertex without a lion becomes
contaminated if adjacent to a contaminated vertex. n lions
suffice; ⌊n/2⌋ do not. Do n − 1 lions suffice for large n?
Known: ⌊n/2⌋ + 1 ≤ L(n) ≤ n. The Lean file uses its own
explicit definitions (upstream definitions were not in the
extracted statement). Not claimed as a proof of the posed
target; the n − 1 question is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (algorithms, distributed, quantum, logic, small,
approximation, computability, codes; Lean-check), statement
lines only, lease IDs saved immediately (leasescs17.log), 38
scout releases ok=True (several nothing_matches/held_elsewhere,
no lease), othersWorking 0 except one exact-matching deal,
crowding unverified. Rest open research/unformalized (exact
matching, LOCAL/CONGEST lower bounds, busy-beaver machines,
ATSP subtour factor, key agreement from one-way functions,
Shannon capacity computability, etc.), released with no claim.
Stored catalogue reused: select-8th-of-16 and sort-25-elements
returned proof_pending on explicit lease, no lease taken;
anti-recurrence-bounded and de-bruijn-minimum-discrepancy
leased, analysed and released ok=True, no claim. Chosen
e-lions-grid from the stored catalogue, explicit lease prefix
51e63a39, ID matched, othersWorking 0, points 0, crowding
unverified, PLAN #3086396, result #3086636, working lease
released ok=True (41 releases ok=True total).

Search (side probes, not formalised; `lions_search.py`,
`lions4.py`, `lions_heur.py` in the CS workspace): exact
breadth-first search over lion positions and contaminated sets
(move, then spread from unoccupied contaminated vertices) —
1 lion cannot clear 2 × 2 or 3 × 3; 2 lions clear 3 × 3 in
6 rounds; 2 lions cannot clear 4 × 4 (512 states exhausted);
3 lions clear 4 × 4 in 6 rounds. Heuristic best-first search
found clearing schedules with n − 1 lions for n = 5 (20
rounds), n = 6 (24 rounds) and n = 7 (36 rounds); a longer
run probing n = 8, 10, 12 was killed incomplete and is not
used. No general n − 1 construction or lower bound was found.

Result — explicitly non-progress (`LionsSubcases.lean`):
- `step_disjoint_occ`: a round never contaminates an occupied
  vertex; `step_empty`: the empty set stays empty;
  `sdiff_subset_step`: contamination persists at unoccupied
  vertices;
- `contam_rowOcc_subset`: under the row sweep (n lions, one
  per column, down one row per round), after round t all
  contamination lies strictly below row t;
- `main_subcase`: the row sweep clears the n × n grid after
  n − 1 rounds — the known upper bound L(n) ≤ n formalised
  under the definitions in the file.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs17.txt; early runs proof-script errors only
— a missing Decidable instance for adjacency, a destructuring
mismatch, and a one-sided row bound in omega — fixed, no
statement change, those runs' sorryAx not claimed), no
sorry/admit/native_decide. Axioms [propext, Classical.choice,
Quot.sound] for all five printed theorems.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 0. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 412, CS iteration 17, QUEUED behind
411. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
