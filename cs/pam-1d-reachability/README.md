# pam-1d-reachability — non-progress subcases (entry 588)

Own explicit definitions, explicitly non-progress; the posed
question — reachability for general one-dimensional piecewise
affine maps (catalogue known: decidable for injective
two-interval maps, for sign conditions on prime valuations of
slopes, for complete two-interval maps and for single-base
slopes; undecidable in dimension 2 and for piecewise rational
maps of degree 2) — is untouched. No decidability,
undecidability or reachability algorithm is proved.

Proved: two-interval piecewise affine evaluation on each side
of the split (`pam_of_lt`, `pam_of_ge`); composition of affine
pieces with multiplying slopes (`aff_comp`); affine iteration
centred at the fixed point and distance scaling by `|a| ^ n`
(`aff_iterate_sub_fixed`, `aff_iterate_dist`); uniqueness and
existence of the affine fixed point for slope not one
(`aff_fixed_unique`, `aff_fixed_point`); translation iteration
`x + n * b` and uniqueness of reaching time for nonzero step
(`aff_one_iterate`, `aff_one_reach_unique`); slope `-1`
involution, period at most two (`aff_neg_one_iterate_two`);
slope `0` constant after one step (`aff_zero_iterate`);
nonzero-slope injectivity (`aff_injective`); Lipschitz
iteration contraction (`lipschitz_iterate_le`); a periodic
point of a strict contraction is a fixed point
(`periodic_eq_fixed_of_contraction`); integer preservation
(`aff_int_preserves`); doubling from `1` is even after a
positive number of steps (`doubling_even`); slope-product
bound `q ^ n` (`slope_product_le`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 0 hits. Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read,
nothing copied, nothing inadvertently seen. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for the nineteen
printed theorems.
