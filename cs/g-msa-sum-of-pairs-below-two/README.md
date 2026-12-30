# g-msa-sum-of-pairs-below-two — non-progress subcases (entry 477)

Own explicit definitions, explicitly non-progress; whether a
(2-ε)-approximation for sum-of-pairs multiple sequence
alignment exists is untouched. No alignment algorithm and no
approximation ratio below two is given here.

Proved: ordered sum-of-pairs cost bounds every single pair
and every centre sum; centre sums add up to the sum-of-pairs
cost, so some centre satisfies k * S_c ≤ SP; the triangle
inequality bounds SP ≤ 2k * S_c for every centre; a column's
ordered mismatch count is at most k * k and is zero exactly
when the column is constant.

Side probes (not formalised, msa82_search.py): exact
sum-of-pairs optima by dynamic programming for random binary
strings (k = 3, lengths 6/8, 300/150 trials; k = 4, lengths
5/6, 200/80 trials) exceeded the sum of pairwise edit
distances by mean factors 1.027–1.046, maximum 1.222. The
pairwise lower bound is nearly tight on those instances and
gives no route to a (2-ε) guarantee or a hardness gap.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all seven
printed theorems. Early runs proof-script errors only
(single_le_sum implicit function, reversed centre-sum
inequality, deprecated push_neg, unused-variable Fintype
ambiguity), fixed with no statement change; those runs'
sorryAx not claimed; lake by elan path.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/title/repositories, code 10 hits
path/repo (statement/catalogue/dossier mirrors), no proofs/
path — non-duplicate, not crowded by exact search. One
unrelated closed upstream review title was returned by the
upstream-scoped query and seen; no bodies/code/diffs read.
Musemath-only, nothing upstream.
