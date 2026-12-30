# type-ii-code-72 — non-progress subcases (entry 479)

Own explicit definitions, explicitly non-progress; existence of
a binary self-dual [72,36,16] extremal Type II code is
untouched.

Proved: weight of an xor via weights and support intersection;
self-orthogonality forces even weight; doubly-even weights
preserved under xor of orthogonal words; complement weight;
a hypothetical doubly-even length-72 code with minimum weight
16 containing the all-ones word has every word zero, all-ones,
or of doubly-even weight between 16 and 56; the [8,4,4]
generator rows are pairwise orthogonal with doubly-even
weights.

Side probes (not formalised, typeii84_search.py /
typeii84_search2.py): Gleason conditions A0=1, A4=A8=A12=0 at
length 72 leave a positive-dimensional solution space, no
contradiction. Neighbouring self-dual codes annealed from nine
[8,4,4] blocks; random-combination sampling found no word of
weight ≤16 in the final neighbour, but sampling is weak (it
misses low-weight words), disclosed. A MILP minimum-weight
search on a randomised neighbour (60 neighbour steps) found a
weight-12 word; time limit reached, optimality not proved.
No [72,36,16] code and no non-existence route found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs84.txt), no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for all
eight printed theorems. Early runs proof-script errors only
(card_compl rewrite form, sum_add_distrib orientation, Orth
unfolding, decidability of Orth, card_filter argument order,
sum_congr goal form), fixed with no statement change, those
runs' sorryAx not claimed; lake by elan path. No
handoffs/reviews/proof/PR bodies read or used.

GitHub search of all of GitHub, exact ID/title, metadata only:
0 exact PRs/issues/title/repositories; code search 15 hits,
path/repo only, including upstream reductions and a variant
proof path proofs/type-ii-code-72.R2.H1.lean — crowded/
duplicate at variant level upstream, no exact-ID proof path.
No bodies/code/diffs read. Musemath-only, nothing upstream.
