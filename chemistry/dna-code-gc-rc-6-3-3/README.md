# dna-code-gc-rc-6-3-3 — non-progress subcases (entry 593)

Left to Solve chemistry iteration 3. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (more than 43
DNA barcodes of length 6 at distance 3; catalogue known: a code with
43 words, upper bound 55), which is untouched. The GC/RC reading
used in the search shadow is GC content exactly 3 and Hamming
distance at least 3 between every pair of words and between every
word and every reverse complement, including itself; that reading
is assumed, not verified against the brief.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue ID/title/known
metadata, avoiding the chem1–2 done/dropped problems.
GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 6 hits, none exact by ID in path/repo,
no `proofs/` path. Verdict: non-duplicate, not crowded by exact
search, no proof on main by path metadata. No bodies/code/diffs/
handoffs read or used, nothing inadvertently seen, no rate limit hit.

Deep search (`dnacode3_search.py`, shadow under the assumed
reading): 1280 words have GC content 3, of which 1088 also satisfy
the self reverse-complement distance condition; conflict graph
54,496 edges, average degree about 100.2. Randomised greedy with
(1,2)-swap local improvement reached a verified 40-word code in
110 seconds; an exact MILP (HiGHS, 100-second limit) also found 40,
with a loose dual bound of 66. Disclosure: a first greedy run had
a simultaneous-addition bug and reported an invalid 45; it was
discarded, fixed, and rerun — only the verified 40 is claimed.
No 44-word code and no improved upper bound found.

Proved in `DnaCodeSubcases.lean`: complementation and reverse
complement are involutions; Hamming distance is a metric bounded by
6; GC content is preserved by reverse complementation (so GC 3 is
preserved); reverse complementation is a Hamming isometry; self-RC
distance at least 3 excludes palindromic codewords; agreement on
five coordinates bounds distance by 1; puncturing bound 1024;
radius-one balls around distance-3 codewords are disjoint; the RC
image of a code has the same size; scale arithmetic (43 < 44 ≤ 55,
sphere packing does not obstruct 44, GC-3 words number 1280);
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem3.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all eighteen printed
theorems. Early runs proof-script errors only (a wrong GC/complement
direction, corrected to preservation; card_filter argument form;
isometry direction; a decide recursion limit replaced by simp),
fixed with no statement weakening, those runs' sorryAx not claimed.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
