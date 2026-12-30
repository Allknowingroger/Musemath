# e-misr-ptas — non-progress subcases (entry 491)

Own explicit definitions, explicitly non-progress; a PTAS for
maximum independent set of axis-parallel rectangles is untouched.
No algorithm, approximation ratio, or running-time bound is given.
Catalogue known: `(2+ε)`-approximation and QPTAS known.

Rectangles are open axis-parallel boxes; overlap is interior
intersection. Proved: `overlap_symm`; `overlap_self_of_valid`;
`not_overlap_of_x_separated` / `not_overlap_of_y_separated`;
`overlap_iff_exists_common` (valid rectangles overlap iff they have
a common interior point); maximal/minimal edge lemmas;
`exists_common_of_pairwise` (Helly: a finite pairwise-overlapping
family has a common interior point);
`eq_of_mem_independent_pairwise` (an independent family meets a
pairwise-overlapping family in at most one rectangle);
`independent_of_subset`; `exists_maximal_independent` (every finite
family has a maximal independent subfamily);
`x_separated_of_common_y` (interval special case: common `y`-range
and no overlap implies `x`-separation); `overlap_shift` and
`overlap_scale` (translation / positive-scaling invariance);
`main_subcase`.

Side probes (not formalised, misr96_search.py): exact optima by
branch and bound on random rectangles versus greedy by right edge
and by area. `n = 24`: OPT mean `12.43`, OPT/greedy means
`1.042`/`1.038`, maxima `1.333`/`1.222`. `n = 36`: OPT mean
`16.09`, means `1.050`/`1.038`, maxima `1.231`/`1.250`. Thin
rectangles `n = 36`: OPT mean `26.60`, means about `1.01`. Large
rectangles `n = 30`: OPT mean `9.38`, means `1.089`/`1.063`,
maxima `1.333`/`1.400`. Random maximal independent set: ratio mean
`1.150`, maximum `1.750`. Interval case: greedy by right endpoint
matched the exact optimum in all `300` trials. Common-core
pairwise-overlapping families: `5000` checked, no Helly violation.
No PTAS and no hardness gap were found; random instances are far
from the worst case.

GitHub all-search exact ID/title metadata only: 0 exact
PRs/issues/title/repositories, code 13 hits path/repo (upstream
statement path, data/cs_lean.json, dossier/atlas/data mirrors),
no proofs/ path; non-duplicate, not crowded by exact search.
Nothing upstream.
