# best-fit-random-order — non-progress subcases (entry 552)

Own explicit definitions, explicitly non-progress; the
random-order Best Fit ratio is untouched. No upper bound,
lower bound or expected-ratio analysis is given. Catalogue
known: between 1.15582656 and 3/2 - 10^-10, title asking
below 1.49 or above 1.16.

Proved: bin loads sum to total size (`sum_load`); volume bound
total size at most the number of bins
(`sum_le_card_of_packing`); two items above 1/2 never share a
bin (`ne_of_large`) and large items need distinct bins
(`card_large_le`); three items at most 1/3 fit together
(`three_small_fit`); a complementary pair fills a bin exactly
(`complementary_pair`); some bin is at least and some at most
the average load (`exists_load_ge_average`,
`exists_load_le_average`); half-full and two-thirds-full
arithmetic shadows of the factor-2 and 3/2 scales
(`card_lt_two_mul_add_one`, `card_le_three_halves`); a Best
Fit choice leaves no more remaining space than any other
feasible bin (`bestFit_le_of_feasible`,
`bestFit_remaining_le`, `bestFit_remaining_nonneg`) and exists
whenever an item fits somewhere (`exists_bestFitChoice`);
permuting arrival order preserves total size and the
large-item count (`sum_perm`, `card_large_perm`), so the
volume and large-item bounds are order-independent;
`constants_window`; `main_subcase`.

GitHub all-search exact ID/title metadata only:
review-crowded at exact-ID level — upstream 1 open review
issue whose title claims a 1.4895 upper bound (title only
seen, disclosed, no body read, nothing used); all-GitHub
exact-ID 0, exact-title 0, repositories 1 exact-name
repository by name only (8 non-matching counted only), code
13 hits path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path, no proof on
main by path metadata. Musemath-only regardless. Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms exactly
[propext, Classical.choice, Quot.sound] for all eighteen
printed theorems.
