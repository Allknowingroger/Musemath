# Constant-GC DNA codes — certified [198, 198], non-progress

Explicit code for the cell (n, d, w) = (8, 4, 4): **198 words**
over {A, C, G, T}, each of length 8 with exactly 4 letters in
{C, G}, pairwise Hamming distance at least 4 (minimum exactly 4).
Hence A₄^GC(8, 4, 4) ≥ 198. The full word list is embedded in
`run.py`, which verifies length, alphabet, GC count, absence of
duplicates, and all 19,503 pairwise Hamming distances exactly.

**Claim.** Interval [198, 198] is the exact size of this code.
The brief's current best lower bound for this cell is 272, so
progress would need at least 273 words (the primary target cell
(10, 6, 5) needs ≥ 153 against a record of 152). This result is
**explicitly non-progress** and does not determine
A₄^GC(8, 4, 4).

Found by iterated local search ((1,2)-swap plateau search with
tabu tenure and random perturbation, ~29M iterations) on the
conflict graph of all 17,920 constant-GC words of length 8 and
weight 4; a first run reached 196, a second seed 198. A bounded
attempt on the primary cell (10, 6, 5) was stopped before
completion and nothing is claimed from it. Search is heuristic
only; the certificate is the exact verification in `run.py`.

Duplicate-disclosed: 10 open PRs on this problem
(#60, #98, #302, #371, #396, #421, #443, #455, #480, #552) may
already certify this or stronger (the brief record itself is
272). Handoff/review bodies were not read or used; no upstream
code was read or copied; no Builds-on.
