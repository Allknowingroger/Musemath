# extremal-square-free-four-letters — subcases (entry 406, non-progress)

Stated problem (CS, Lean-check): a word is square-free if it
has no factor `xx` with `x` nonempty. Is it true that in
every square-free word over four letters one can insert a
letter somewhere (also at the ends) so that the word stays
square-free? Known true for five or more letters, false for
three letters; no exception on four letters found up to
length 1000 in a partial search. The Lean file uses its own
explicit index-based definition of a square factor. Not
claimed as a proof of the posed target; words over four
letters using all four letters, of length at least two, are
untouched in general.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (data, strings, optimization, discrete,
information, algebra, probability, topology; Lean-check),
statement lines only, lease IDs saved immediately
(leasescs11.log), 12 scout releases ok=True (several fields
returned nothing_matches / held_elsewhere, no lease),
othersWorking 0, crowding unverified. Stored catalogue
reused; shuffle-squares-4-avoidable probed and released
ok=True, no claim. Avoided dead ends incl.
sync-avoiding-word-2n-2, shear-relation-all-rationals,
max-minimal-dominating-sets, one-rule-srs-nonlooping,
similar-2x2-implies-sse.
Chosen extremal-square-free-four-letters explicit lease
prefix a5081f0b, ID matched, othersWorking 0, points 0,
crowding unverified, PLAN #3084552, result #3084718,
working lease released ok=True (14 releases ok=True total).
Search: annealing over square-free words minimising the
number of valid insertions, lengths 8/10/12/14/16/20/32/
48/80, best counts 12/13/14/15/16/18/28/47/83 — far from
zero; no counterexample found.

Result — explicitly non-progress
(`ExtremalSquareFreeSubcases.lean`):
- `squareFree_insert_absent`: inserting a letter absent
  from the word, at any position, preserves square-freeness
  (any alphabet);
- `exists_insertion_of_missing`: a square-free word missing
  some letter admits a square-free insertion;
- `mem_of_no_insertion`: a counterexample must use every
  letter;
- `exists_insertion_fin4_of_length_le_one`: over four
  letters, square-free words of length at most one admit a
  square-free insertion;
- `example_squareFree` / `example_validInsertionCount`:
  explicit length-20 word
  `13101312101213121020` is square-free with exactly 18
  valid insertions of 84 possible.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs11.txt; first run proof-script errors
only — length-arithmetic form, getElem append lemma,
mem lemma name — fixed, no statement change, that run's
sorryAx not claimed), no sorry/admit/native_decide.
Axioms exactly [propext, Classical.choice, Quot.sound] for
the four general theorems, [propext, Quot.sound] for
example_squareFree, [propext] for
example_validInsertionCount.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 0. Handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork). Entry 406, CS
iteration 11, QUEUED behind 405.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
