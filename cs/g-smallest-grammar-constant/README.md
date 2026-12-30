# g-smallest-grammar-constant — non-progress subcases (entry 486)

Own explicit definitions, explicitly non-progress; constant-factor
approximation of the smallest grammar is untouched. No approximation
algorithm, ratio bound, or hardness result is given.

`grammarSize` is the sum of right-hand-side lengths; a straight-line
program step is a terminal or concatenation of two earlier steps.
Proved: trivial one-rule grammar size equals string length; pair-rule
(Re-Pair-style) grammar size is twice the rule count; every rule
length is at most the grammar size; step `idx` produces length at
most `2 ^ idx`, so generating length `n` needs `n ≤ 2 ^ k` for steps
below `k`; the doubling program of `k + 1` steps generates `a`
repeated `2 ^ k` times.

Side probes (not formalised, grammar91_search.py): Re-Pair grammar
size 12/16/20/24 on `a^n`, 17/24/30/36 on Fibonacci words and
24/36/48/60 on Thue–Morse at lengths 64/256/1024/4096; random binary
mean 35.6/97.0/283.9/867.7 (20 trials), random 4-letter mean
51.2/156.8/484.5/1536.8; greedy longest-repeated-substring heuristic
comparable or worse except Thue–Morse at length 64. No constant-factor
algorithm and no hardness gap found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs91.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] trivial, [propext, Quot.sound] pair-rules/rule-length,
exactly [propext, Classical.choice, Quot.sound] length bound,
doubling and main. Early runs proof-script errors only (split
naming, mem_map/single_le_sum argument forms, match reduction,
append-lookup branch), fixed with no statement change, those runs'
sorryAx not claimed; lake by elan path. No handoffs/reviews/proof/PR
bodies read or used, nothing inadvertently seen.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 12 hits path/repo only (upstream statement/reductions
paths, dossier/data/catalogue/atlas mirrors, no proofs/ path).
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata; Musemath-only regardless, nothing upstream.
