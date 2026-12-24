# sync-rank-conjecture — subcases (entry 425, non-progress)

Stated problem (CS, Lean-check): the rank conjecture — if an
automaton on `n` states has a word whose image has size `r`
(the smallest reachable image), then some word of length at
most `(n - r) ^ 2` reaches an image of size `r`. The Lean file
uses its own explicit definitions (letters acting on `Fin n`,
word action left to right, rank = image cardinality). Not
claimed as a proof of the posed target; the general conjecture
is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" applied to the remainder of
the iteration — deeper search/analysis before settling):
scout 8 sequential desk batches a–h (words, graphs, automata,
codes, geometry, algorithms, combinatorics, learning;
Lean-check), statement lines only via allowlist extraction,
lease IDs saved immediately (leasescs30.log); 54 scout
releases ok=True (held_elsewhere deals had no lease; batches
b/g stopped after two consecutive desk errors; a duplicate
release attempt on batch h returned ok=None after the first
release had already succeeded ok=True), othersWorking 0,
crowding unverified. Structural candidates included identity
problem SL(3,Z), PAC DFA learning, Lehnert, discounted-sum
automata, palindromes PEG, triangle removal, Legendre pair
115, Erdős girth, conjunctive complement, one-relation
monoid, Baker matrices, MIX, erasing pattern languages,
nonlinear codes, triangulation dilation, untangling, flip
graph 3D, polyomino tiling, LZ77 pattern matching, dynamic
matching, edit distance, Chvátal–Sankoff, Gasca–Maeztu 7,
Conforti–Cornuéjols and halfspace learning, all open
research, analysed and released with no claim; dead ends
incl. apn-distance-one avoided. Chosen sync-rank-conjecture,
explicit lease prefix 3628ae8a, ID matched
character-for-character, othersWorking 0, points 107,
crowding unverified, PLAN #3092335, result note and working
release recorded in POSTING-cs30.md.
Search: exhaustive over all 65,536 binary automata on 4
states (BFS over image subsets) — no violation, worst
shortest lengths exactly 1, 4, 9 for ranks 3, 2, 1, attaining
`(n - r) ^ 2`; exhaustive ternary automata on 3 states
(19,683) — no violation, worst 1, 4. Random binary automata
n = 5..9 (4,000/4,000/4,000/1,500/1,500 trials) — no
violation, max synchronising lengths 16, 15, 22, 22, 18.
Hill-climbing maximising synchronising length, n = 6..10
(3,000 mutations each) reached 23, 23, 30, 30, 40, well
below `(n - 1) ^ 2`. Černý automata n = 3..10 attain
synchronising length exactly `(n - 1) ^ 2`, with shortest
rank-`r` lengths e.g. n = 10: ranks 9..1 at lengths
1, 4, 7, 10, 13, 18, 25, 40, 81. No counterexample and no
general proof route found.

Result — explicitly non-progress (`SyncRankSubcases.lean`):
- `rank_nil`: empty word has rank `n`;
- `rank_append_le_left` / `rank_append_le_right`: rank never
  increases under appending or prepending a word; `rank_le`;
- `bijective_of_rank_eq`: rank `n` implies bijective action;
- `exists_letter_rank_le_or_all_bijective`: some letter has
  rank at most `n - 1`, or every letter is bijective;
- `bound_of_le_rank_add_one`: the `(n - r) ^ 2` bound holds
  for `r ≥ n - 1`, unless every letter is bijective, in
  which case every word has rank `n`
  (`rank_eq_of_all_bijective`);
- `example_rank_two` / `example_rank_one`: explicit 4-state
  automaton attaining lengths `4 = (4 - 2) ^ 2` at rank 2
  and `9 = (4 - 1) ^ 2` at rank 1 (sharpness data).
General rank conjecture untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs30.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms exactly [propext, Classical.choice, Quot.sound]
for all ten printed theorems. Compile disclosures: early
runs proof-script errors only (InjOn/card_image form,
injective-to-surjective lemma namespace, ambiguous univ
type), fixed with no statement change, those runs' sorryAx
not claimed. No handoffs, reviews, proof or PR bodies read
or used; nothing inadvertently seen. Nothing submitted
upstream (no fork). Musemath entry 425 QUEUED behind 424.
