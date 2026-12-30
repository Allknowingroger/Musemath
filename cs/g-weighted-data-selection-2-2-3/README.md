# g-weighted-data-selection-2-2-3 — non-progress subcases (entry 528)

Own explicit definitions, explicitly non-progress; weighted data
selection for vector-valued regression and whether
`F_weighted(2,2,3) = 13/8` (catalogue window
`13/8 ≤ F_weighted(2,2,3) ≤ 11/6 - ε₀`) are untouched. No data
selection rule, regression estimator, or bound on
`F_weighted(2,2,3)` is formalised.

Proved: a weighted mean of a constant is that constant
(`wmean_const`) and lies between any lower and upper bounds on the
data (`le_wmean_of_le`, `wmean_le_of_le`); weights summing to one
have variance factor `∑ wᵢ² ≥ 1/|s|`, so uniform weights are
variance-optimal (`one_le_card_mul_sum_sq`); capping every weight
by `M` caps the variance factor by `M` (`sum_sq_le_of_le`);
uniform weights on a selected subset of size `m` have variance
factor exactly `1/m` (`sum_sq_uniform`); weighted squared error
about any centre splits into error about the weighted mean plus
squared displacement (`weighted_sq_decomp`); some weight is
nonzero (`exists_weight_ne_zero`); catalogue constants arithmetic
(`constants_window`). `main_subcase` combines these.

Side probes (not formalised, weighted133_search.py): subset-uniform
variance factors 3.0/2.0/1.5 at selection fractions 1/3, 1/2, 2/3;
random exponential weights gave mean variance factor about
1.81–1.98; leverage-based subset selection in scalar regression
gave variance ratio mean 1.078 at fraction 1/2 and 1.022 at 2/3.
No selection rule approaching the catalogue window and no lower
bound found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims the conjecture
proved via a sum-of-squares certificate (title only seen,
disclosed, no body read, nothing used), all-GitHub exact-ID 0,
exact-title 0, repositories 0; code 10 hits path/repo only
(dossier/data/atlas mirrors, own Musemath mention), no `proofs/`
path. Review-crowded at exact-ID level, no proof on main by path
metadata; Musemath-only regardless. Nothing upstream.
