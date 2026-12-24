# firing-squad-five-states — subcases (entry 407, non-progress)

Stated problem (CS, Lean-check): a line of n ≥ 2 identical
finite-state cells, each seeing its two neighbours (or the
border), starts with the leftmost cell in a 'general' state
and all others quiescent; quiescent cells with quiescent or
border neighbours stay quiescent. A solution makes all cells
enter the 'fire' state simultaneously and for the first time
at time 2n − 2, for every n. Six states suffice (Mazoyer
1987) and four do not. Does a solution with five states
(quiescent, general and fire included) exist? The Lean file
uses its own explicit definitions (upstream `Rule` /
`MinimalTimeSolution` definitions were not in the extracted
statement). Not claimed as a proof of the posed target;
existence of a five-state rule is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (networks, combinatorics, algorithms, automata,
words, geometry, learning, codes; Lean-check), statement
lines only, lease IDs saved immediately (leasescs12.log),
45 scout releases ok=True (batch a nothing_matches twice,
several held_elsewhere, no lease), othersWorking 0 except
apn-distance-one othersWorking 1 in batch h, crowding
unverified. Structural candidates analysed/released, no
claim: Conforti–Cornuéjols, Gasca–Maeztu 7, Thomassé–
Charbit, splay-split, Cardoso subset bound, sync-aperiodic,
firing-squad, APN distance one; rest open research/
unformalized. Avoided dead ends incl. sync-avoiding-word-2n-2,
shear-relation-all-rationals, max-minimal-dominating-sets,
one-rule-srs-nonlooping, similar-2x2-implies-sse,
extremal-square-free-four-letters.
Chosen firing-squad-five-states explicit lease prefix
ecc54509, ID matched, othersWorking 0, points 65, crowding
unverified, PLAN #3084969, result note and working release
recorded in POSTING-cs12.md.
Search: annealed local search over 5-state rule tables
(180 entries, quiescence constraints fixed), scoring early
firing plus non-firing at time 2n − 2 for n = 2..12;
11 restarts in 50 seconds, best score 1000, no length
synchronised. No SAT/CP solver available locally.

Result — explicitly non-progress
(`FiringSquadSubcases.lean`):
- `front_quiescent`: cell i is still quiescent at every
  time t < i (influence travels at speed 1);
- `agreement_of_lt`: for n < m, length-n and length-m
  evolutions agree at cell i < n at every time t with
  i + t + 2 < 2n;
- `two_mul_le_syncTime_add_two`: any rule synchronising
  every length n ≥ 2 for the first time at time T satisfies
  2n ≤ T + 2, i.e. 2n − 2 is the minimum possible time;
- `three_le_card`: at least three states are necessary.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs12.txt; early runs proof-script errors
only — dot-notation/variable inclusion, cfgAt equation
form, Finset DecidableEq, centre-cell rewrite — fixed, no
statement change, those runs' sorryAx not claimed; one
invocation failed before checking, lake not on PATH), no
sorry/admit/native_decide. Axioms exactly
[propext, Quot.sound] for front_quiescent, agreement_of_lt
and two_mul_le_syncTime_add_two,
[propext, Classical.choice, Quot.sound] for three_le_card.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 65. Handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork). Entry 407, CS
iteration 12, QUEUED behind 406.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
