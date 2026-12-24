# sync-aperiodic-strong-n-1 — subcases (entry 408, non-progress)

Stated problem (CS, Lean-check): an automaton is aperiodic
if for every word w there is m such that w^m and w^(m+1)
act in the same way. Does every strongly connected
aperiodic automaton with n states have a reset word of
length at most n − 1? Known upper bound floor(n(n+1)/6);
no example above n − 1 is known. The Lean file uses its
own explicit definitions (upstream definitions were not in
the extracted statement). Not claimed as a proof of the
posed target; the general bound for n ≥ 3 is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (scheduling, packing, coloring, languages,
verification, cryptography, databases, compilers; Lean-check),
statement lines only, lease IDs saved immediately
(leasescs13.log), 24 scout releases ok=True (several
nothing_matches/held_elsewhere/JSONDecodeError, no lease),
othersWorking 0, crowding unverified. Structural candidates
analysed/released, no claim: telephone broadcast, Santa
Claus LP gap, rich words, surjective CA periodic points,
Cardoso subset bound, MIX, SSE decidability, single-axiom
21, Shannon capacity computability; rest open research/
unformalized. Avoided dead ends incl. sync-avoiding,
shear, dominating, srs, similar, squarefree, firing-squad.
Chosen sync-aperiodic-strong-n-1 explicit lease prefix
b77b9978, ID matched, othersWorking 0, points 65, crowding
unverified, PLAN #3085200, result #3085259, working lease
released ok=True (25 releases ok=True total).
Search: random strongly connected aperiodic automata
(2–4 letters, exact semigroup aperiodicity check) for
n = 3, 4, 5 (5945, 1194, 64 tested) found maximum reset
lengths 2, 3, 3 against bounds 2, 3, 4 — no counterexample.

Result — explicitly non-progress
(`AperiodicSubcases.lean`):
- `bijective_word_eq_id`: in an aperiodic automaton, any
  word acting bijectively acts as the identity;
- `bijective_letter_eq_id`: every permutation letter is
  the identity;
- `main_two`: full posed bound for n = 2, every alphabet
  size k — reset word of length at most 1;
- `main_one`: bound for n = 1 (empty word).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs13.txt; early runs proof-script errors
only — List HPow instance, doc-comment placement, base
case form, push-Not form — fixed, no statement change,
those runs' sorryAx not claimed; one invocation failed
before checking, lake not on PATH), no
sorry/admit/native_decide. Axioms exactly [Quot.sound]
bijective_word_eq_id and bijective_letter_eq_id,
[propext] main_one,
[propext, Classical.choice, Quot.sound] main_two.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 65. Handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork). Entry 408, CS
iteration 13, QUEUED behind 407.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
