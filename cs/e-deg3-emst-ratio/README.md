# e-deg3-emst-ratio — non-progress subcases (entry 524)

Own explicit definitions, explicitly non-progress; the
all-dimension degree-3 vs unrestricted Euclidean MST ratio
(catalogue known: 1.4473177… ≤ ρ ≤ 1.514) is untouched. No
improved upper bound and no lower-bound family is formalised.

Proved: restricting the feasible set cannot lower the optimum
(`min_subset_ge`); ratio at least one and ratio/multiplicative
bound equivalence (`one_le_ratio`, `ratio_le_of_le`,
`le_of_ratio_le`); tree degree-sequence counting — a leaf exists
(`exists_degree_le_one`, `exists_leaf`) and few vertices can have
degree at least four (`four_mul_card_high_degree_le`); star cost
and centre degree (`star_cost_and_degree`); the abstract star
metric lower bound `2m - 3` and its ratio form
(`abstract_star_lower`, `abstract_star_ratio`), which exceeds
the Euclidean window and shows angular geometry is essential;
unit-spoke chord/dot-product relation
(`dot_le_half_of_chord_ge_one`, `one_le_chord_of_dot_le_half`);
replacement cost (`replacement_extra`); centre-plus-square ratio
`(3 + √2) / 4` between 1.10 and 1.11 (`centre_square_ratio`);
catalogue-constant arithmetic (`constants_window`).
`main_subcase` combines these.

Side probes (not formalised, emst129_search.py): exact
degree-≤3 MST by Prüfer enumeration for n = 7, 8 random points
in dimensions 2, 3, 5, 10 gave mean ratios at most 1.0026 and
maxima at most 1.0215; centre-plus-ring ratios 1.1036 (m = 4),
1.0702 (m = 5), 1.0000 (m = 6, 7, 8); abstract star metric
ratios 1.25/1.4/1.5/1.5714 for m = 4/5/6/7 leaves. No improved
upper bound and no lower-bound family found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims an improved
ratio below 1.5 (title only seen, disclosed, no body read,
nothing used), all-GitHub exact-ID 0, exact-title 0,
repositories 0; code 10 hits path/repo only (dossier/data/atlas
mirrors, own Musemath mention), no `proofs/` path.
Review-crowded at exact-ID level, no proof on main by path
metadata; Musemath-only regardless. Nothing upstream.
