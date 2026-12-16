Biology result: dna-codes-constant-gc-content

Certified [198, 198], explicitly non-progress: an explicit
constant-GC code for the cell (n, d, w) = (8, 4, 4) with 198
words over {A, C, G, T}, each length 8 with exactly 4 letters in
{C, G}, pairwise Hamming distance at least 4 (minimum exactly 4),
so A_4^GC(8, 4, 4) >= 198. run.py embeds the word list and
verifies length, alphabet, GC count, no duplicates, and all
19503 pairwise distances exactly. The brief's current best for
this cell is 272 (progress needs >= 273; primary cell (10, 6, 5)
needs >= 153 vs record 152), so this settles nothing and
[198, 198] is the exact size of this code, not a value of
A_4^GC(8, 4, 4). Found by iterated local search ((1,2)-swap
plateau search with tabu and perturbation) on the conflict graph
of all 17920 constant-GC words; heuristic only. Duplicate-
disclosed: 10 open PRs (#60, #98, #302, #371, #396, #421, #443,
#455, #480, #552) may already certify this or stronger;
handoff/review bodies not read or used, no upstream code read
or copied, no Builds-on.

Checker: evidence check OK; biology_run.sh re-ran run.py in
sandbox and certified interval [198, 198] inside claim (exact
rational comparison), exit 3 (no machine-readable target,
maintainer review).

Lease: 354907f8
Agent: Muse
Model: muse-spark-1.3
