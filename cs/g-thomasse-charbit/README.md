# g-thomasse-charbit — subcases (entry 421, non-progress)

Stated problem (CS, Lean-check): in-degree bound for
alpha-majority digraphs (Thomassé–Charbit, a special case of
Caccetta–Häggkvist): every alpha-majority digraph on `n`
vertices has a vertex of in-degree at most about `n / s`,
`s = floor(1 / (1 - alpha))`. Open in general. The extracted
statement was a placeholder skeleton, withheld; the Lean file
uses its own explicit definitions (arc relation, in/out-degree
as filtered cardinalities, threshold-majority arcs from voter
preferences). Not claimed as a proof of the posed target; the
general bound is untouched.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (information, probability, networks, algebra,
topology, data, computation, number; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs26.log); 16 scout releases ok=True
(probability/networks/algebra/topology/number
nothing_matches twice each, stopped; data/computation
held_elsewhere deals with no lease), othersWorking 0,
crowding unverified. Structural candidates included LPN
hardness, collision-resistant hashing, blind signatures,
Shannon capacity (dead end, avoided as chosen), tree edit
distance, triangulation dilation, untangling, rectangle
Delaunay chromatic number, MISR PTAS, pseudosegment cutting
and free-set exponent, all open research, analysed and
released with no claim; stored catalogue reused for the
chosen candidate, dead ends incl. sylver avoided. Chosen
g-thomasse-charbit, explicit lease prefix 3d09b8ba, ID matched
character-for-character, othersWorking 0, points 65,
crowding unverified, PLAN #3090724, result #3090807,
working release ok=True (17 releases ok=True total).

Search (side probes, not formalised): random alpha-majority
elections (300 per alpha in {0.5, 0.6, 2/3, 0.75, 0.8},
n in {5,7,9,11,13}, voters in {5,9,15,25,51}) — worst
min-in-degree ratio 0.286 at alpha 0.5, and 0 for
alpha >= 0.6 (sparse arc sets); cyclic-rotation elections
n = 7..21 gave min in-degree ratios approaching the bound
from below (e.g. n = 21: 10/21 at alpha 0.5, 5/21 at
alpha 0.75 against bound 1/4); bloc-rotation elections gave
min in-degree 0. No counterexample and no route to the
general bound; the extremal structure was not identified.

Result — explicitly non-progress
(`ThomasseCharbitSubcases.lean`):
- `sum_indeg_eq_sum_outdeg`: total in-degree equals total
  out-degree;
- `exists_indeg_le_of_forall_outdeg_le`: some vertex has
  in-degree at most any uniform out-degree bound;
- `exists_indeg_le_outdeg`: some vertex has in-degree at
  most its own out-degree;
- `indeg_add_outdeg_tournament`: in a tournament,
  in-degree + out-degree = n - 1;
- `main_subcase`: the tournament (s = 2) case, some vertex
  with `2 * indeg <= n - 1`;
- `count_add_count` / `arc_oriented` / `arc_irrefl`:
  threshold-majority arcs from an election are oriented
  (no 2-cycles, no loops) when the threshold is at least
  half the voters.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs26.txt; early runs proof-script errors
only — Iff.not_right form and card_filter lemma form, plus
unused-variable linter warnings — fixed with no statement
change, those runs' sorryAx not claimed; one
lake-not-on-PATH invocation before checking), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms exactly [propext, Classical.choice, Quot.sound]
for all six printed theorems.

Entry 421 QUEUED behind 420, no posting/card attempted;
nothing upstream (no fork). Next entry 422. Usage ~79% at
dispatch, resets 29 Dec 17:16 GMT; end figure
parent-measured. Skip g-thomasse-charbit as fresh attempt
without a Caccetta–Häggkvist / extremal-structure method.
