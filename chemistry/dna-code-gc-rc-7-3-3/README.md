# dna-code-gc-rc-7-3-3 — non-progress subcases (entry 633)

Left to Solve chemistry iteration 43 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): more than 138 DNA
barcodes of length 7 at distance 3. Assumed reading,
disclosed and not verified against the brief: GC content
exactly 3, Hamming distance at least 3 pairwise and against
every reverse complement including itself. That problem is
untouched here: no 139-word code is exhibited and no
impossibility is proved.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-42 done/dropped problems. No working lease,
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

Deep search under the assumed reading (`dnacode43_search.py`):
4432 of the 4480 GC-content-3 words pass the self-RC
distance condition; conflict graph 334296 edges, average
degree about 150.9. Randomised greedy with (1,2)-swap
improvement reached a verified 119-word code in 86 trials;
exact MILP (HiGHS, 120 s limit) found only 86 with dual
bound 434, far from deciding. Iterated destroy-and-repair
(`dnacode43b_search.py`, 803 iterations) reached a verified
123-word code. No 139-word code and no improved upper bound
was found; 123 is below the catalogue record 138.

Proved Lean subcases, explicitly non-progress
(`DnaCode7Subcases.lean`): complementation and reverse
complementation are involutions with no fixed word in odd
length (centre letter); Hamming distance is a metric
bounded by 7, zero iff equal; GC content is preserved by
reverse complementation; reverse complementation is a
Hamming isometry; self-RC distance is always odd (centre
always mismatches, other positions mismatch in mirror
pairs), so self-RC distance at least 3 iff it is not 1;
agreement on six coordinates bounds distance by 1;
puncturing bound (code size at most 4096); radius-one
balls around distance-3 codewords are disjoint; RC image
of a code has the same size; scale arithmetic (138 < 139,
sphere packing `22 * 139 ≤ 4 ^ 7` does not obstruct 139,
GC-3 words number 4480); `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem43.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all
twenty-three printed theorems. Early run proof-script
errors only (centre simp step, mirror-pair orientation),
fixed with no statement weakening, that run's sorryAx not
claimed; lake by elan path from the main snapshot.

Entry 633 QUEUED behind 632, no posting/card attempted;
nothing upstream. Next entry 634.
Skip `dna-code-gc-rc-7-3-3` as a fresh attempt without a
new code-construction or upper-bound method.
