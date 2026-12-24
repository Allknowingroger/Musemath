# nonchalant-words-three-letters — subcases (entry 414, non-progress)

Stated problem (CS, Lean-check): the nonchalant (greedy) word
over a three-letter alphabet starts with the first letter and
repeatedly inserts the earliest possible letter at the rightmost
possible position so that the word stays square-free (no factor
XX with X nonempty). Does this greedy procedure ever get stuck?
The Lean file uses its own explicit definitions (the extracted
statement contained a placeholder skeleton, which was withheld,
so upstream definitions were not available). Not claimed as a
proof of the posed target; the never-stuck question itself is
untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (networks, data, security, parallel, streaming,
online, robotics, vision; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs19.log), 19 scout releases ok=True (a/c/g/h
nothing_matches twice each, e two JSONDecodeError deals plus
nothing_matches, several held_elsewhere, no lease),
othersWorking 0 throughout, crowding unverified. Structural
candidates analysed/released, no claim: streaming reachability,
LZ77 pattern matching, polytestable hereditary properties,
dynamic matching, IP proximity, smallest grammar, FLIP Max-Cut,
2D sandpile, LOCAL colouring/matching/MIS, parallel max-flow,
perfect matching in NC, CONGEST SSSP, congested-clique lower
bounds, restricted Santa Claus, online makespan. Rest open
research/unformalized. Stored catalogue reused for the chosen
candidate. Chosen nonchalant-words-three-letters, explicit lease
prefix fd97f2fe, ID matched character-for-character,
othersWorking 0, points 0, crowding unverified, PLAN #3087671,
result #3087844, working lease released ok=True (20 releases
ok=True total).

Search (side probe, not formalised; `nonchalant_search.py` in
the CS workspace): simulating the greedy rightmost-earliest
insertion reached length 2001 without getting stuck in about
2 s. Of 2000 steps, 1892 were appends; insertion suffix lengths
were 0 (1892 times), 1 (63), 2 (38), 4 (5), 7 (1) and 15 (1),
so the maximum suffix touched was 15. Letter counts at length
2001 were 733/646/622. No invariant or construction proving
the procedure never stops was found.

Result — explicitly non-progress (`NonchalantSubcases.lean`):
- `squareFree_insert_absent`: inserting a letter absent from a
  square-free word, at any position, keeps it square-free;
- `extendable_of_missing`: a square-free word over Fin 3
  missing a letter can always be extended, so a word at which
  the greedy procedure is stuck must use every letter;
- `length_le_three_of_squareFree_fin_two`: a square-free word
  over Fin 2 has length at most 3;
- `greedy_eight_squareFree`: the eighth greedy word 12131231
  is square-free (kernel `decide +kernel`, disclosed).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs19.txt; early runs proof-script errors only
— unnamed-hypothesis omega bounds, append associativity and
index-rewrite motives, replaced by an optional-index
definition — fixed, no statement change, those runs' sorryAx
not claimed), no sorry/admit/native_decide, no linter warnings
in the final run. Axioms [propext, Classical.choice, Quot.sound]
for the three general theorems, [propext] for
greedy_eight_squareFree.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, points 0. Handoffs/reviews/proof/PR bodies
not read or used, nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 414, CS iteration 19, QUEUED behind
413. Usage ~79% at dispatch, resets 29 Dec 17:16 GMT; end
figure to be measured by parent.
