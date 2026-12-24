# srs-aaa-babb — subcases (entry 415, non-progress)

Stated problem (CS, Lean-check): words over {a, b} rewrite by
aaa → ε and babb → abbba; is every rewrite sequence finite?
Unknown, tried by all termination provers since 2007. The Lean
file uses its own explicit definitions. Not claimed as a proof
of the posed target; general termination is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (words, languages, verification, type, proof,
complexity, strings, automata; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs20.log), 35 scout releases ok=True (several
nothing_matches/held_elsewhere/too_many_leases, no lease),
othersWorking 0 throughout, crowding unverified. Structural
candidates analysed/released, no claim: unambiguous CFG
equivalence, finitely ambiguous CFL union, boolean identity
length 16, single axiom implication/negation 21, SRS aaa/babb.
Rest open research/unformalized or prior dead ends. Chosen
srs-aaa-babb, explicit lease prefix ed8166c6, ID matched
character-for-character, othersWorking 0, points 65, crowding
unverified, PLAN #3088132, result #3088210, working lease
released ok=True (36 releases ok=True total).

Search (side probe, not formalised; `srs20_search.py` in the
CS workspace): with m b's, write the a-gap vector; aaa subtracts
3 from a gap and babb is (u,1,0,v) → (u+1,0,0,v+1). Exhaustive
cycle search to depth 30, gaps capped at 12, from all gap
vectors with entries < 4 for m ≤ 6 and 3000 sampled starts for
m = 7, 8, found no loop; 5000 random runs (9 gaps) max 26
steps. No weighted-gap potential can work: it would need
w_i > w_{i-1} + w_{i+2} at every position.

Result — explicitly non-progress (`SrsSubcases.lean`):
- `countB_step`: the number of b's is invariant;
- `length_step_aaa` / `length_step_babb`: lengths change by
  exactly −3 / +1;
- `no_infinite_of_countB_le_two`: a word with at most two b's
  admits no infinite rewrite sequence (second rule needs
  three b's, first strictly shortens);
- `no_infinite_of_countB_eq_zero`: same with no b.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs20.txt; early runs proof-script errors only
— simp/omega forms for length and count goals — fixed, no
statement change, those runs' sorryAx not claimed), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext] countB_step, [propext, Quot.sound] all
other printed theorems.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 65. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 415, CS iteration 20, QUEUED behind
414. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
