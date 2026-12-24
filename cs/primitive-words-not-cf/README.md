# primitive-words-not-cf — subcases (entry 409, non-progress)

Stated problem (CS, Lean-check): over {0,1}, let Q be the
set of primitive words (nonempty, not u^k for k ≥ 2). Is Q
context-free? Long-standing open conjecture
(Dömösi–Horváth–Ito); Q is known not unambiguous,
deterministic or linear context-free. The Lean file uses
its own explicit definitions (upstream definitions were
not in the extracted statement). Not claimed as a proof
of the posed target; context-freeness untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (security, parallel, streaming, online,
robotics, vision, words, automata; Lean-check), statement
lines only, lease IDs saved immediately (leasescs14.log),
23 scout releases ok=True (several
nothing_matches/held_elsewhere/JSONDecodeError, no lease),
othersWorking 0, crowding unverified. Structural
candidates analysed/released, no claim: set agreement
registers, CCV in NC, congested clique, Santa Claus LP
gap, online makespan, ATSP subtour factor, SL(3,Z)
membership/identity, polyregular equivalence, CFG
multiplicity, smooth words, reset word in NC, finitely
ambiguous CFL union, Madlener–Otto, MIX, Cardoso subset
bound, PAC learning DFA; rest open
research/unformalized. Avoided dead ends incl. sync,
shear, dominating, srs, similar, squarefree, firing,
aperiodic. Chosen primitive-words-not-cf explicit lease
prefix 8c8c039f, ID matched, othersWorking 0, points
107, crowding unverified, PLAN #3085367, result
#3085408, working lease released ok=True (24 releases
ok=True total).
Search: primitive binary counts lengths 1..16 exact
(2,2,6,12,30,54,126,240,504,990,2046,4020,8190,16254,
32730,65280, Möbius formula); a^i b^j (i,j ≥ 1) always
primitive; two-1 words non-primitive only in obvious
periodic cases — standard pumping/intersection routes
give no contradiction.

Result — explicitly non-progress
(`PrimitiveWordsSubcases.lean`):
- `primitive_singleton`: one-letter words are primitive;
- `primitive_of_prime_length`: non-constant word of
  prime length is primitive;
- `not_primitive_replicate`: constant word of length
  at least two is not primitive;
- `not_primitive_append_self`: `w ++ w` is not primitive;
- `primitive_reverse`: reversal preserves primitivity;
- `main_subcase`: prime-length non-constant word and
  its reverse are primitive.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs14.txt; early runs proof-script errors
only — dvd orientation, prime-zero form, length-one
cases, append associativity, replicate-length rewrite —
fixed, no statement change, those runs' sorryAx not
claimed), no sorry/admit/native_decide. Axioms exactly
[propext] not_primitive_replicate and primitive_reverse,
[propext, Classical.choice, Quot.sound] the other
printed theorems.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 107. Handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork). Entry 409, CS
iteration 14, QUEUED behind 408.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
