# dna-code-gc-rc-7-4-3 — non-progress subcases (entry 635)

Left to Solve chemistry iteration 45 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): more than 36 DNA
barcodes of length 7 at distance 4. Assumed reading,
disclosed and not verified against the brief: GC content
exactly 3, Hamming distance at least 4 pairwise and against
every reverse complement including itself. This is a File
entry whose checker is not ready, so it cannot be settled
on the desk; a verified Lean subcase is not a settlement,
and "proof accepted · statement being verified" elsewhere
is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-44 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 0, all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 5 hits,
path/repo only, none with the exact ID in path/repository,
no `proofs/` path. Verdict: **non-duplicate, not crowded
by exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies, code, diffs, or
handoffs were read or used, no rate limit hit.

Deep search (`dnacode45_search.py`,
`dnacode45b_search.py`, shadow under the assumed reading):
4480 words have GC content 3, of which 3904 pass the
self reverse-complement distance-at-least-4 condition;
conflict graph 1,201,472 edges, average degree about
615.5. Randomised greedy with repair reached a verified
29-word code; iterated local search with (1,2)-swaps and
perturbation reached a verified 32-word code, still below
the record 36. Exact MILP (HiGHS, 90 s limit) incumbent
only 20 with dual bound 196, not useful. No 37-word code
and no improved upper bound found.

Proved Lean subcases, explicitly non-progress
(`DnaCode743Subcases.lean`): complementation and reverse
complement are involutions, no word equals its reverse
complement; Hamming distance is a metric bounded by 7,
zero iff equal; GC content is preserved by reverse
complementation, GC 3 leaves four AT letters; reverse
complementation is a Hamming isometry; self-RC distance
is always odd, so at least 4 iff at least 5 iff not 1
or 3; agreement on five coordinates bounds distance by
two; puncturing bound (code size at most 1024); radius-one
balls around distance-4 codewords are disjoint; RC image
of a code has the same size; scale arithmetic (36 < 37,
sphere packing `22 * 37 ≤ 4 ^ 7` does not obstruct 37,
GC-3 words number 4480); `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem45.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all
twenty-five printed theorems. Early run proof-script
errors only (extra sum-congruence steps, deprecated
`push_neg`), fixed with no statement weakening, that
run's sorryAx not claimed; lake by elan path from the
main snapshot.

Entry 635 QUEUED behind 634, no posting/card attempted;
nothing upstream. Next entry 636.
Skip `dna-code-gc-rc-7-4-3` as a fresh attempt without
the exact posed constraints or a new code-construction
or upper-bound method.
