# e-worst-case-triangulation-dilation — non-progress subcases (entry 498)

Own explicit definitions, explicitly non-progress; the worst-case
dilation constant `δ*` for minimum-dilation triangulations is
untouched. No lower bound above the regular 84-gon value `1.44116…`
and no general upper bound below `1.5949` is given.

Proved: `pathCost_nonneg`; `dist_le_pathCost` (every polygonal path
costs at least the direct distance, so dilation is at least `1`);
`one_le_ratio`; `ratio_pair` (a direct edge has ratio exactly `1`);
`chain_mono` (adding edges preserves paths); `pathCost_le` (`k` edges
of length at most `L` cost at most `k * L`); `dist_add_add` and
`dist_neg_neg` (translation/reflection invariance); `dist_smul_smul`
and `ratio_smul` (scaling invariance of ratios);
`exists_min_dilation` (a minimum among finitely many candidates
exists); `csSup_le_of_forall_le` (a uniform bound bounds the
supremum); `square_ratio` and `sqrt_two_bounds` (the square forces
dilation `√2`, with `1.414 < √2 < 1.415`); `midpoint_path` (a
collinear midpoint path has dilation exactly `1`); `main_subcase`.

Side probes (not formalised, dilation103_search.py): fan/Delaunay
dilation of regular `n`-gons up to `n = 128` (fan `1.470215` at
`n = 84`, `1.482887` at `n = 100`); exact minima over all
triangulations of regular `n`-gons for `n ≤ 12` reach only `1.414214`;
diagonal-flip local search from the fan improves regular `24`-gons to
`1.425882` and `32`-gons to `1.439948` but stalls at the fan for
`48`-gons; Delaunay dilation on random point sets averaged `1.3742`
(max `1.4411`) at `n = 200`; perturbing the regular `84`-gon raised
Delaunay dilation (mean `1.5074` at `σ = 0.001`) rather than lowering
the minimum. No lower-bound family and no upper-bound argument found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 13 hits
path/repo only, including variant proof paths
`proofs/e-worst-case-triangulation-dilation.R1.H1.lean` and
`.R1.H2.lean` upstream (no bodies read, nothing used or copied).
Verdict: crowded/duplicate at variant level upstream, no exact-ID
proof path; Musemath-only regardless. Nothing upstream.
