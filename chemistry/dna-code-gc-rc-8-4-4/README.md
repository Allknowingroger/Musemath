# dna-code-gc-rc-8-4-4 — non-progress subcases (entry 636)

Left to Solve chemistry iteration 46 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): more than 136 DNA
barcodes of length 8 at distance 4. Assumed reading,
disclosed and not verified against the brief: GC content
exactly 4, Hamming distance at least 4 pairwise and against
every reverse complement including itself. This is a File
entry whose checker is not ready, so it cannot be settled
on the desk; a verified Lean subcase is not a settlement,
and "proof accepted · statement being verified" elsewhere
is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-45 done/dropped problems. No working lease,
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

Deep search (`dnacode46_search.py`,
`dnacode46b_search.py`, `dnacode46c_search.py`, shadow
under the assumed reading): 17920 words have GC content
4, of which 17440 pass the self reverse-complement
distance-at-least-4 condition (self-RC distance
distribution 0:96, 2:384, 4:3648, 6:6528, 8:7264);
conflict graph 9,110,096 edges, average degree about
1044.7. Randomised greedy reached a verified 81-word
code and iterated local search a verified 95; sampled
minimum-degree greedy reached 97 and iterated local
search a verified 101, still well below the record 136.
A (1,2)-swap tabu search seeded with that code ran
854,908 iterations with no improvement. No 137-word code
and no improved upper bound found.

Proved Lean subcases, explicitly non-progress
(`DnaCode844Subcases.lean`): complementation and reverse
complement are involutions; Hamming distance is a metric
bounded by 8, zero iff equal; GC content is preserved by
reverse complementation, GC 4 leaves four AT letters;
reverse complementation is a Hamming isometry; self-RC
distance is always even, so at least 4 iff not 0 or 2;
reverse-complement fixed words exist in even length and
are excluded by the self condition; a word and its
reverse complement cannot both lie in a cross-distance-4
code; agreement on five coordinates bounds distance by
three; puncturing bound (code size at most 1024);
radius-one balls around distance-4 codewords are
disjoint; RC image of a code has the same size; scale
arithmetic (136 < 137, sphere packing `25 * 137 ≤ 4 ^ 8`
does not obstruct 137, GC-4 words number 17920);
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem46.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all
twenty-five printed theorems; lake by elan path from the
main snapshot.

Entry 636 QUEUED behind 635, no posting/card attempted;
nothing upstream. Next entry 637.
Skip `dna-code-gc-rc-8-4-4` as a fresh attempt without
the exact posed constraints or a new code-construction
or upper-bound method.
