# greedy-superstring-ratio — subcases (entry 422, non-progress)

Stated problem (CS, Lean-check): greedy superstring merging
(longest overlap first) is at most 3 times the shortest
superstring and can be almost 2.4 times as long; improve
either bound. Open in general. The Lean file uses its own
explicit definitions (overlap as largest suffix/prefix match,
merge, fold-merge). Not claimed as a proof of the posed
target; neither bound is improved.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (matrices, hashing, sorting, languages,
verification, compilers, streaming, robotics; Lean-check),
statement lines only via allowlist extraction, lease IDs
saved immediately (leasescs27.log); 14 scout releases
ok=True (matrices/hashing/sorting/compilers/streaming/
robotics nothing_matches twice each, stopped;
held_elsewhere deals with no lease), othersWorking 0,
crowding unverified. Structural candidates included
one-relation monoid word problem, Madlener–Otto, reset word
in NC, Lehnert, UFA complement, MIX, conjunctive complement
closure and C2 interpolants, all open research, analysed
and released with no claim; stored catalogue reused for the
chosen candidate, dead ends incl. thomasse avoided. Chosen
greedy-superstring-ratio, explicit lease prefix 8c82352f,
ID matched character-for-character, othersWorking 0,
points 0, crowding unverified, PLAN #3090941, result #3091111,
working release ok=True (15 releases ok=True total).

Search (side probe, formalised in part): randomised local
search over small string families (worst greedy tie-breaking
by BFS over merge states vs optimal overlap path by
permutation), alphabets 2–4, lengths 4–7, 4–6 strings,
hill-climbing; best ratio found 3/2 (five binary strings
aaabab, ababab, bababa, aababa, ababaa: greedy worst length
15, optimal merge order length 10), far below the known
2.4 lower bound; run stopped after that best was found and
further trials were not used. No improved bound.

Result — explicitly non-progress
(`GreedySuperstringSubcases.lean`):
- `length_merge`: merge length = |a| + |b| − overlap;
- `length_merge_le_two_mul_max`: two-string merge at most
  twice the longer string;
- `length_foldMerge_le`: folding merges never exceeds the
  sum of lengths;
- `example_max_overlap` / `example_some_overlap_five`:
  initial pairwise overlaps of the explicit family at most
  5, some equal to 5;
- `example_greedy_length`: explicit greedy merge sequence
  (overlaps 5, 5, 5, then 0) of length 15;
- `example_opt_length`: another merge order of length 10;
- `example_ratio`: 15/10 = 3/2.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs27.txt; first run proof-script errors
only — foldMerge termination, length_merge omega form —
fixed by foldl formulation with no statement change, that
run's sorryAx not claimed), no sorry/admit/native_decide,
no linter warnings in the final run. Axioms exactly
[propext, Quot.sound] for length_merge,
length_merge_le_two_mul_max, length_foldMerge_le and
main_subcase; none for the three example theorems.

Entry 422 QUEUED behind 421, no posting/card attempted;
nothing upstream (no fork). Next entry 423. Usage ~79% at
dispatch, resets 29 Dec 17:16 GMT; end figure
parent-measured. Skip greedy-superstring-ratio as fresh
attempt without a new lower-bound construction / upper-bound
method.
