# shuffle-square-two-cuts — subcases (entry 411, non-progress)

Stated problem (CS, Lean-check): a shuffle square is a word
whose letters can be split into two equal subsequences, for
example 010212 (012 and 012). Take a word on two letters in
which each letter occurs an even number of times. Can it always
be cut into three pieces (some may be empty) that can be put
together again, in some order, to a shuffle square? The Lean
file uses its own explicit definitions (upstream definitions
were not in the extracted statement). Not claimed as a proof of
the posed target; the general conjecture is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (trees, graphs, codes, automata, words, geometry,
learning, combinatorics; Lean-check), statement lines only,
lease IDs saved immediately (leasescs16.log), 17 scout releases
ok=True (several nothing_matches/held_elsewhere, no lease),
othersWorking 0 except one Kolakoski deal, crowding
unverified. Structural candidates analysed/released, no claim:
K6-minor-free homomorphism-distinguishing closure, explicit
list-decodable codes, one-way permutations, Kolakoski
recurrence, minimum-weight triangulation PTAS, freeze-tag
approximation, two-sided Simes, Gaussian graphical models,
truthful auctions, triangle removal, Gasca–Maeztu 7, track
number, Chvátal–Sankoff, Legendre pair 115; rest open
research/unformalized. Avoided dead ends incl. sync, shear,
dominating, srs, similar, squarefree, firing, aperiodic,
primitive, smooth. Chosen shuffle-square-two-cuts from the
stored catalogue, explicit lease prefix 42012516, ID matched,
othersWorking 0, points 0, crowding unverified, PLAN #3085887,
result note and working release recorded in STATUS.

Search (side probe, not formalised; `shuffle_search.c` in the
CS workspace): exhaustive over all even-count binary words,
shuffle-square test by diff-queue breadth-first search, zero /
one / two cuts. One cut already suffices up to length 22:
length 18: 131072 words, 83972 need 0 cuts, 47100 need 1;
length 20: 524288 words, 342468 / 181820; length 22: 2097152
words, 1399296 / 697856; none needed 2 cuts and no
counterexample. The length-24 exhaustive run was killed
incomplete and is not used. Random even-count words also
needed at most one cut: length 24, 20000 trials (14705 / 5295
for 0 / 1 cuts); length 36, 1000 trials (763 / 237); length
40, 500 trials (324 / 176). No counterexample found; the
general two-cut construction resisted.

Result — explicitly non-progress (`ShuffleSquareSubcases.lean`):
- `shuffleSquare_append`: shuffle squares are closed under
  append; `shuffleSquare_self_append`: `u ++ u` is one;
- `shuffleSquare_length_even`, `shuffleSquare_countP_even`:
  necessary parity conditions;
- `twoCuts_four_runs` / `twoCuts_three_runs`: words with at
  most four runs (decomposed form, even letter totals) need at
  most two cuts;
- `shuffleSquare_pattern`, `twoCuts_two_bs`: a letter
  occurring exactly twice (other letter even) needs at most
  two cuts.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs16.txt; first run proof-script errors only —
append-association normalisation, an ambiguous implicit in a
merge segment, an undetermined half-length in omega goals —
fixed, no statement change, that run's sorryAx not claimed),
no sorry/admit/native_decide. Axioms: none for
shuffleSquare_append, [propext] shuffleSquare_self_append,
[propext, Quot.sound] for the other printed theorems.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 0. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 411, CS iteration 16, QUEUED behind
410. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
