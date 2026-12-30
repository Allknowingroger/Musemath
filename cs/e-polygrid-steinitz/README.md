# e-polygrid-steinitz — non-progress subcases (entry 530)

Own explicit definitions, explicitly non-progress; whether every
3-connected planar graph on n vertices has a convex 3-polytope
realisation with integer coordinates polynomially bounded in n is
untouched (catalogue known `n^{O(log n)}` for triangulations claimed
Dec 2026; `2^{O(n)}` general). No realisation construction, grid
bound, or lower bound is formalised.

Proved: the integer box `[0,B]^3` has exactly `(B+1)^3` points
(`card_box`), distinct vertices in it give `n ≤ (B+1)^3`
(`card_le_box`), boxes are monotone (`box_mono`); a nonzero integer
determinant has `|d| ≥ 1` (`one_le_abs_det`), the lattice-tetrahedron
volume `≥ 1/6` shadow (`volume_ge_of_det`); convex combinations stay
within coordinate bounds (`convex_coord_le`, `convex_coord_nonneg`);
Euler/face arithmetic `E + 6 ≤ 3V` and `F + 4 ≤ 2V`
(`edges_le_of_euler`, `faces_le_of_euler`, `degree_sum_window`);
moment-curve coordinates `t^3 ≤ n^3` for `t < n`
(`moment_curve_le`, `moment_curve_lt`); polynomial monotonicity
(`poly_mono`); translation/scaling of differences
(`translate_diff`, `scale_diff`). `main_subcase` combines these.

Side probes (not formalised, steinitz135_search.py): prism/pyramid
families fit grid `B ≈ n/2`; parabola polygon plus apex `B = m^2`;
moment curve `B = (n-1)^3`; counting gives only `B ≥ n^{1/3}-1`
(B ≥ 21 at n = 10000) and stacked-volume `B ≳ ((n-4)/6)^{1/3}`, far
from any obstruction; random small tetrahedra had `|det| = 1` in
11.9% of nonzero cases. No polynomial construction for general
3-connected planar graphs and no superpolynomial lower-bound family
found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path. Non-duplicate, not crowded by exact
search, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
