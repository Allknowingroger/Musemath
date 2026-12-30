# e-free-set-exponent — non-progress subcases (entry 581)

Own explicit definitions, explicitly non-progress; the posed
question — the largest exponent `α` such that every straight-line
drawing of a planar graph on `n` vertices contains a free set
(no three vertices collinear) of size `n ^ α` (catalogue known:
`1/2 ≤ α ≤ 0.9859`) — is untouched. No exponent bound, upper or
lower, is proved.

Proved: free sets are hereditary (`free_subset`); sets of at most
two points are free (`free_of_card_le_two`); collinearity
permutation (`collinear_swap_left`, `collinear_swap_right`);
points on the parabola `y = x ^ 2` form a free set of any
prescribed size (`not_collinear_parab`, `free_parab_image`,
`card_parab_image`); three distinct points on an affine line or a
vertical line are collinear (`not_three_on_line`,
`not_three_on_vertical`); each horizontal or vertical fibre of a
free set has at most two points (`card_filter_snd_le_two`,
`card_filter_fst_le_two`), so a free set using `m` rows or columns
has at most `2 * m` points (`card_le_two_mul_card_rows`,
`card_le_two_mul_card_cols`) and two rows allow at most four
(`card_le_four_of_two_rows`); collinearity is preserved by
translations and nonzero scalings (`collinear_translate`,
`collinear_smul`); a largest free subset exists
(`exists_largest_free`); every point outside an
inclusion-maximal free set lies on a line through two of its
points (`exists_collinear_of_maximal`); triple count
(`card_triples`); scale arithmetic (`scale_window`);
`main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims a faithful
formalisation of Dujmović–Morin Open Problem 1 with the upper
bound improved below `log 22 / log 23` — title only seen,
disclosed, no body read, nothing used (that bound is neither
proved nor used here); all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 10 hits, path/repo only
(dossier/data/atlas mirrors), no `proofs/` path. Verdict:
review-crowded at exact-ID level, no proof on main by path
metadata. No bodies/code/diffs/handoffs read, nothing copied.
Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all nineteen
printed theorems.
