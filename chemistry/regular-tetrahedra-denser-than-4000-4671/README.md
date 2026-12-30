# regular-tetrahedra-denser-than-4000-4671 — non-progress subcases (entry 610)

Left to Solve chemistry iteration 20. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (pack
regular tetrahedra more densely than `4000/4671`; catalogue
metadata: best density known `4000/4671 = 0.856347…`, a crystal
with four tetrahedra per cell, proved upper bound about
`1 - 3·10⁻¹²`), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--19 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 exact matches (8 tokenised results counted
only), all-of-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 5 hits, path/repo only, none with the exact ID in path
or repository, no `proofs/` path. Verdict: **non-duplicate, not
crowded by exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read or
used, no rate limit hit.

Deep search (`tetra20_search.py`, `tetra20c_search.py`,
`tetra20d_search.py`): periodic cells with `N = 1, 2, 4` regular
tetrahedra (coordinate model edge `2√2`, volume `8/3`), overlap by
separating-axis penetration depth over face normals and edge-edge
cross axes, penalty optimisation (Nelder--Mead / differential
evolution) over reduced cell, centres and orientations.
Disclosures: a first version returned a spurious density `2.0`
from a near-degenerate cell whose short lattice vectors fell
outside the enumerated image range; it was discarded and replaced
by a reduced-cell parametrisation with images in `[-2,2]³`. That
version timed out with no output (objective evaluated three times
per call) and its successor was killed part-way; the structured
version (`tetra20d_search.py`) completed the parallel-lattice and
double-lattice families and one four-cell seed before being
killed. Best feasible densities found: parallel lattice `0.332791`
(below the known `18/49 ≈ 0.367347` parallel optimum, so the
search did not even recover that), double lattice `0.502545`,
four-cell fixed-orientation `0.311174`, generic four-cell
fcc-seeded `0.435093` -- all far below the record `0.856348`. No
denser packing and no upper bound found; heuristic densities are
not claimed optimal.

Proved in `TetrahedraPackingSubcases.lean`: the coordinate model
is regular (all edge squared lengths `8`), centroid the origin,
circumradius squared `3`, adjacent outward normals dot `-1`
(unnormalised, cosine `-1/3`); dihedral angle `θ` with
`cos θ = 1/3` satisfies `5θ < 2π < 6θ` (five tetrahedra around an
edge leave a gap, six overlap -- the classical tiling
obstruction); volume `a³/(6√2)` positive, cubic scaling, `8/3` at
edge `2√2`; surface area `8√3` for the model; density shadow
`nV/C` at most `1` under volume additivity, scale invariant,
antitone in cell volume; beating the record iff
`C < nV·4671/4000`, for four model tetrahedra per cell iff
`C < 1557/125 = 12.456`; record between `8563/10000` and
`8564/10000` with gap `671/4671` to `1`; catalogue upper bound
window; parallel density `18/49` and honeycomb density `1/3` far
below the record; dimer arithmetic; contact-pair counting;
search-value ordering; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem20.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-three printed
theorems and `[propext, Quot.sound]` for `contact_pairs`. Early
runs proof-script errors only (extra `norm_num`/`ring`, deprecated
`push_neg`, unused variables, surface-area `nlinarith` form,
unknown `div_lt_div_iff`, decimal-literal and natural-division
parsing of the record arithmetic), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path
from the main snapshot.
Entry 610 QUEUED behind 609, no posting/card attempted; nothing
upstream. Next entry 611.
