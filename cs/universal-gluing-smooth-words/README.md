# universal-gluing-smooth-words — subcases (entry 410, non-progress)

Stated problem (CS, Lean-check): a finite word on letters 1, 2
with no three equal letters in a row has derivative the word of
its run lengths, omitting a first or last run of length one. A
word is smooth if it and all its derivatives have no three equal
letters in a row. Given two smooth words u, v, is there always w
with u++w++v smooth? The Lean file uses its own explicit
definitions (upstream definitions were not in the extracted
statement). Not claimed as a proof of the posed target; universal
gluing untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (type, proof, complexity, combinatorics, strings,
automata, learning, optimization; Lean-check), statement lines
only, lease IDs saved immediately (leasescs15.log), 38 scout
releases ok=True (several nothing_matches/held_elsewhere, no
lease), othersWorking 0, crowding unverified. Structural
candidates analysed/released, no claim: C/K reducibility, EPPA
tournaments, quadratic uncertainty, Thomassé–Charbit, Legendre
pair 115, Chvátal–Sankoff, smooth words, Kolakoski complement,
Sylver coinage 16, MMS constant; rest open
research/unformalized. Avoided dead ends incl. sync, shear,
dominating, srs, similar, squarefree, firing, aperiodic,
primitive. Chosen universal-gluing-smooth-words explicit lease
prefix 88476ef7, ID matched, othersWorking 0, points 65,
crowding unverified, PLAN #3085576, result #3085623, working
lease released ok=True (39 releases ok=True total).

Search: exact smooth-word counts by length 1..15
(2,4,6,10,14,18,26,34,42,50,62,78,94,110,126); exact gluing
search over all 12996 pairs of smooth words of length at most 8:
314 pairs admit no joining word of length at most 8, e.g.
u=11211, v=1121121 first join at middle length 10
(w=2212112122). No short universal joining bound; general
gluing resisted.

Result — explicitly non-progress (`SmoothWordsSubcases.lean`):
- `smooth_deriv`: derivative of a smooth word is smooth;
- `smooth_of_deriv`: one-step condition plus smooth derivative
  gives smoothness;
- `glue_empty_left`/`glue_empty_right`: empty-side gluing;
- `explicit_glue`: the hard pair above joined by the length-10
  word (minimality not formalised).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs15.txt; early runs proof-script errors only —
well-founded runs definition not reducible by decide, replaced
by structural runsAux; iterate lemma orientation; missing
Decidable instance — fixed, no statement change, those runs'
sorryAx not claimed), no sorry/admit/native_decide. Axioms
exactly [propext] smooth_deriv, smooth_of_deriv,
glue_empty_left; [propext, Quot.sound] explicit_glue,
main_subcase.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 65. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 410, CS iteration 15, QUEUED behind
409. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
