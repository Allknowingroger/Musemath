# one-cell-foam-body-centred-cubic-optimal — non-progress subcases (entry 616)

Left to Solve chemistry iteration 26 (general catalogue; the
algebraic limit cycles / CRN chaos cluster steer ended and the
user returned the loop to the general catalogue from this
iteration). Explicitly **non-progress**: own explicit definitions,
not claimed as the posed problem. Exact posed target (statement
lines extracted from the desk deal): for a lattice `G` in `ℝ³`,
`p(G)` is the infimum of the perimeter over all measurable
fundamental domains of `G`; `G_bcc` is
`{λ(a,b,c) : a,b,c ∈ ℤ all even or all odd}` with `λ = 4^(-1/3)`,
fundamental domains of volume `1`. Question: is
`p(G) ≥ p(G_bcc)` for every lattice `G` with `|det g| = 1`?
Voronoi-cell or convex-cell results do not count, nor does the
Weaire--Phelan foam. That question is untouched here.

Scouting: desk batch a dealt two general-catalogue problems;
chosen `one-cell-foam-body-centred-cubic-optimal` on its dealt
lease, the other scout lease
(`heisenberg-odd-ring-first-excited-state`) released ok=True.
PLAN note attempted twice and result note once, each returned
`ok=None` (unverified, disclosed); working lease released
ok=True. Disclosure: a catalogue `known` field seen in an
earlier iteration contains an explicit degree-4 formula for a
sibling entry; it was not used or copied, and `known` fields
were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 11 hits, path/repo only, exact-ID
paths being the upstream statement path and a dossier mirror,
no `proofs/` path. Verdict: **non-duplicate, not crowded by
exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read
or used, no rate limit hit.

Deep search (`kelvin26_search.py`): normalised areas
`A / V^(2/3)` — sphere isoperimetric bound 4.835976, flat
regular truncated octahedron (bcc Voronoi) 5.314740, rhombic
dodecahedron (fcc Voronoi) 5.345392, optimised hexagonal prism
5.719106 at height/side √3, cube 6. Bcc covolume check
`4λ³ = 1`, nearest-neighbour distance `√3 λ ≈ 1.091124`. No
lattice or domain beating bcc and no general lower bound found;
the gap between the sphere bound and the truncated octahedron
is about 9.9%.

Proved in `KelvinFoamSubcases.lean`: normalised-area-cubed
scale invariance and positivity; cube normalised cube 216;
truncated octahedron normalised cube `27(37+30√3)/16`, between
`5.31³` and `5.32³`; rhombic dodecahedron normalised cube
`108√2`, between `5.34³` and `5.35³`; truncated octahedron
strictly beats rhombic dodecahedron, cube and every hexagonal
prism (prism normalised cube at least `108√3`, AM--GM
factorisation); sphere constant cubed `36π` between `4.83³`
and `4.84³`, below the truncated octahedron; abstract
isoperimetric and infimum shadows for `p(G)`; bcc parity
lattice closed under negation/addition, nonzero triple squared
length at least 3; covolume `4λ³ = 1` from `λ³ = 1/4`, λ and
nearest-neighbour-squared bounds; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem26.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-six printed
theorems, `[propext, Quot.sound]` for `isBcc_neg`/`isBcc_add`,
`[propext]` for `isBcc_zero`/`isBcc_one_one_one`. Early runs
proof-script errors only (noncomputable definition, goals
already closed, π bound too weak, even/odd square forms, hex
prism factorisation), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main
snapshot.
Entry 616 QUEUED behind 615, no posting/card attempted; nothing
upstream. Next entry 617.
