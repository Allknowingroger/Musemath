# dna-code-gc-rc-10-6-5 — non-progress subcases (entry 640)

Left to Solve chemistry iteration 50 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): more than 64 DNA
barcodes of length 10 at distance 6. Assumed reading,
disclosed and not verified against the brief: GC content
exactly 5, Hamming distance at least 6 pairwise and against
every reverse complement including itself. This is a File
entry whose checker is not ready, so it cannot be settled
on the desk; a verified Lean subcase is not a settlement,
and "proof accepted · statement being verified" elsewhere
is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-49 done/dropped problems. No working lease,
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

Deep search (`dnacode50_search.py`, `dnacode50b_search.py`,
`dnacode50c_search.py`, `dnacode50d_search.py`, shadow
under the assumed reading): 258048 words have GC content
5, of which 238848 pass the self reverse-complement
distance-at-least-6 condition (self-RC distance
distribution 2:3840, 4:15360, 6:64000, 8:97280,
10:77568). Random quaternary linear codes: a first
unoptimised search timed out at 90 s after finding four
`[10,4,6]` codes and was replaced; the optimised search
found twelve `[10,4,6]` codes in 368420 trials (the
Griesmer sum `6+2+1+1=10` is met exactly), whose best
cosets contain 66 to 76 GC-content-5 words, but
reverse-complement-compatible subsets of those cosets
reached only 25 to 32 words. Sampled minimum-degree
greedy over the full pool (60 restarts) reached a verified
45-word code, and iterated local search (removal and
refill) a verified 47-word code, still well below the
record 64. No 65-word code and no improved upper bound
found.

Proved Lean subcases, explicitly non-progress
(`DnaCode1065Subcases.lean`): complementation and reverse
complement are involutions; Hamming distance is a metric
bounded by 10, zero iff equal; GC content is preserved by
reverse complementation and by complementation, GC 5
leaves five AT letters, and a word is at distance 10 from
its complement; reverse complementation is a Hamming
isometry; self-RC distance is always even, so at least 6
iff not 0, 2 or 4; reverse-complement fixed words exist in
even length and are excluded by the self condition; a word
and its reverse complement cannot both lie in a
cross-distance-6 code, and the code and its
reverse-complement image are disjoint, so their union
doubles the size; agreement on five coordinates bounds
distance by five; puncturing bound (code size at most
1024); radius-two balls around distance-6 codewords are
disjoint; RC image of a code has the same size; scale
arithmetic (64 < 65, ball size 436 with
`436 * 65 ≤ 4 ^ 10` not obstructing 65, GC-5 words number
258048, Griesmer sum `6 + 2 + 1 + 1 = 10`);
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem50.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all
twenty-eight printed theorems; lake by elan path from the
main snapshot. Early runs proof-script errors only
(unknown `Fin.sum_univ_ten`, sum-expansion form), fixed
with no statement weakening, those runs' sorryAx not
claimed.

Entry 640 QUEUED behind 639, no posting/card attempted;
nothing upstream. Next entry 641.
Skip `dna-code-gc-rc-10-6-5` as a fresh attempt without
the exact posed constraints or a new code-construction
or upper-bound method.
