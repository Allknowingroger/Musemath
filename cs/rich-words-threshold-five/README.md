# rich-words-threshold-five — subcases (entry 413, non-progress)

Stated problem (CS, Lean-check): how little repetition is
possible in a palindrome-rich word on five letters? A word is
rich when it has the maximum possible number of distinct
palindromic factors, length + 1 including the empty word. The
Lean file uses its own explicit definitions (the extracted
statement contained a placeholder skeleton, which was withheld,
so upstream definitions were not available). Not claimed as a
proof of the posed target; the repetition-threshold question
itself is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (sorting, hashing, strings, graphs, automata,
combinatorics, geometry, learning; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs18.log), 30 scout releases ok=True (batches a–c
nothing_matches twice each, several held_elsewhere, no lease),
othersWorking 0 throughout, crowding unverified. Structural
candidates analysed/released, no claim: Erdős girth/spanners,
Thomasse–Charbit, triangle removal, conjunctive-grammar
complement, Madlener–Otto, rich words, Adian monoid
baaabaaa = aaba, word equations in NP, planar 3-edge-colouring,
Conforti–Cornuéjols, Chvátal–Sankoff, track number, polyomino
tiling, Euclidean MST, free-set exponent, Gaussian graphical
models, sample compression, ReLU width, Borel games. Rest open
research/unformalized. Chosen rich-words-threshold-five from
batch e / stored catalogue, explicit lease prefix b406a37f, ID
matched character-for-character, othersWorking 0, points 0,
crowding unverified, PLAN #3086888, result note and working
lease release recorded in POSTING-cs18.md / STATUS.md.

Search (side probes, not formalised; `rich_search2.py`,
`rich_search3.py`, `rich_search4.py` in the CS workspace; an
earlier brute-force version `rich_search.py` timed out at 280 s
with no output and was replaced): rich extension tested by the
unioccurrent-longest-palindromic-suffix criterion with Manacher
radii, sanity-checked against brute-force palindromic-factor
counts on 200 short words. Greedy exponent-minimising search:
rich words of length 300 over five letters with maximum factor
exponent 2.5; length 300 at exponent cap 2.5, length 145 at
cap 2.25, only length 16 at cap 2.0. Depth-first search:
rich words of length 200 with every factor exponent at most 2
(found in a few hundred nodes, all seeds), but exponent < 2
(square-free) stuck at length 33. Exhaustive
canonical-renaming DFS over rich square-free five-letter words
terminated: 2130 nodes, maximum length 33, e.g.
010232010201410201023201020141014. So exponent 2 is a sharp
dividing line in these searches; no infinite family at
exponent 2 and no threshold proof was found.

Result — explicitly non-progress (`RichWordsSubcases.lean`):
- `card_palFactors_le`: a word of length n has at most n + 1
  distinct palindromic factors (appending a letter creates at
  most one new one, the longest palindromic suffix);
  `defect_eq_zero_iff`: defect zero exactly for rich words;
- `isRich_reverse`: richness is preserved by reversal;
- `isRich_nil`, `isRich_singleton`: empty and one-letter
  words are rich;
- `existsUnique_new_palFactor`: a rich extension of a rich
  word creates exactly one new distinct palindromic factor;
- `exampleWord_isRich`, `exampleWord_squareFree`: an explicit
  rich square-free word of length 21 over five letters
  (kernel `decide +kernel`, disclosed).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs18.txt; early runs proof-script errors only
— infix/suffix orientation, a length-zero lemma name, and
`decide` recursion depth replaced by `decide +kernel` — fixed,
no statement change, those runs' sorryAx not claimed), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext, Classical.choice, Quot.sound] for all
seven printed theorems.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 0. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 413, CS iteration 18, QUEUED behind
412. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
