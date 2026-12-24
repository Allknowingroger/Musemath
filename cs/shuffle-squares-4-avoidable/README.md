# shuffle-squares-4-avoidable — subcases (entry 435, non-progress)

Stated problem (CS, Lean-check): a shuffle square is a nonempty
word whose positions can be split into two sets that spell the
same word (an interleaving of two copies of one word).  Is there
an infinite word over a 4-letter alphabet none of whose factors
(contiguous blocks) is a shuffle square?  Over 3 letters there
are only finitely many such words; over 5 letters infinite ones
exist (Davies, Dec 2026).  The Lean file uses its own explicit
definitions (`Merge`, `ShuffleSquare`, `ShuffleSquareFree`).
Not claimed as a proof of the posed target; the 4-letter
question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time" — roughly double analysis/search before
settling): scout 8 sequential desk batches a–h (networks, data,
security, parallel, streaming, online, robotics, vision;
Lean-check), statement lines only via allowlist extraction,
lease IDs saved immediately (leasescs40.log); 19 scout releases
ok=True (batches a/e/g/h `nothing_matches` twice each, batch c
two JSONDecodeError deals then `nothing_matches`, several
`held_elsewhere` deals with no lease), othersWorking 0,
crowding unverified.  Structural candidates included streaming
reachability, triangle detection, directed feedback vertex set,
chromatic number in 2^n, tree edit distance, 2D sandpile,
LOCAL-model colouring/MIS/fractional matching, CCV, online
makespan on many machines, Best Fit random order and ATSP
subtour factor two, all open research, analysed and released
with no claim; dead ends incl. chvatal-sankoff avoided.  Chosen
candidate from the stored catalogue, explicit lease.

Search (side probes, not formalised): canonical-renaming DFS
with a diff-queue shuffle-square factor test (state = difference
string between the two copy prefixes; even letter counts as a
necessary-condition filter).  Exhaustively, binary
shuffle-square-free words have length at most 3 (canonical word
010) and ternary ones at most 11 (canonical counts by length
1,1,2,3,5,6,8,6,5,2,1; longest 01202102012), consistent with
the stated finiteness over 3 letters.  Over 4 letters the
canonical counts grow by a factor of about 2.1 per letter:
counts at lengths 9–26 are 3, 5, 13, 24, 62, 121, 297, 594,
1430, 2954, 6973, 14505, 33615, 70211, 160765, 336971,
763929, 1607519 in a 3,000,001-node capped exhaustive search
(depth cap 26, cap reached; counts at length 26 are therefore
a lower bound for the full count at that length, earlier
lengths exact).  Randomised backtracking reached a fully
verified shuffle-square-free word of length 48 on the first
restart
(012131230123121023130123213013123032310213020321).
Longer runs reached lengths 64, 80 and 300 but the factor test
hit its state cap on some long factors (2, 25 and 2056 cap
hits respectively), so those words are not claimed
shuffle-square-free; an early length-200 run used a
factor-length cap of 64 and is likewise not claimed, and a
first exhaustive run crashed on a depth overflow before the
depth cap was added.  No infinite word, no morphism and no
length bound was found.

Proved Lean subcases, explicitly non-progress
(`ShuffleSquaresSubcases.lean`):
* `merge_length`, `shuffleSquare_even_length`: a shuffle square
  has even length;
* `merge_perm`, `merge_count`, `shuffleSquare_count_even`:
  every letter occurs an even number of times in a shuffle
  square;
* `shuffleSquare_self_append`: `u ++ u` is a shuffle square for
  nonempty `u`; `shuffleSquare_pair_same`: `[a, a]` is one;
* `not_shuffleSquare_singleton`, `not_shuffleSquare_pair_ne`:
  no singleton or pair of distinct letters is one;
* `shuffleSquareFree_of_nodup`: a word with all letters
  distinct is shuffle-square-free;
* `not_shuffleSquareFree_fin_two`: every binary word of length
  at least 4 contains a shuffle-square factor (an equal
  adjacent pair, or an alternating block `abab`), so binary
  shuffle-square-free words have length at most 3;
* `main_subcase`: combined form.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs40.txt), no sorry/admit/native_decide, no
linter warnings in the final run.  Axioms exactly [propext] for
`shuffleSquare_self_append`/`shuffleSquare_pair_same`,
[propext, Quot.sound] for the other printed theorems except
`shuffleSquareFree_of_nodup`/`main_subcase`
[propext, Classical.choice, Quot.sound].  Early runs had
proof-script errors only (count induction form, append
normalisation, sublist lemma names/direction, subst direction,
permutation middle form), fixed with no statement change; those
runs' sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written, handoffs/reviews/proof
bodies not read or used, nothing inadvertently seen.  Nothing
submitted upstream (no fork); Musemath entry 435 QUEUED behind
434.  Skip shuffle-squares-4-avoidable as a fresh attempt
without a morphism/construction or a bounded-length proof
method.
