# peierls-hubbard-antiaromatic-rings-bond-alternation — non-progress subcases (entry 624)

Left to Solve chemistry iteration 34 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (exact statement
extracted from the desk deal): for every L >= 4 divisible by
4 and all U, k, a > 0, the minimum over t >= 0 of
lambda0(H(t)) + k sum (t_j - a)^2, with H(t) the Hubbard
Hamiltonian on the full fermionic Fock space, is attained at
a bond-alternating point t_{j+2} = t_j. That conjecture is
untouched here: no proof or counterexample for general
L, U, k, a is given.

Scouting: desk batch a one unparseable HTTP 503 deal then a
dealt lease for an already-done problem; batch b dealt two
already-dropped problems; all three scout leases released
ok=True. Explicit lease attempts for three checking-status
candidates returned already_solved; the chosen problem was
leased explicitly (lease prefix 14abfa59), PLAN note attempts
x2 and result note x1 returned ok=None (unverified,
disclosed), working lease released ok=True. Disclosure: a
catalogue `known` field seen in an earlier iteration contains
an explicit degree-4 formula for a sibling entry; it was not
used or copied, and `known` fields were not printed in this
iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: the chosen problem was not searched — the search scope
stopped on a GitHub 403 rate limit during a dropped
candidate, so **crowding is unverified**; Musemath-only
regardless. Dropped crowded candidates searched first,
metadata only (exact-ID review titles / variant proof paths
seen, titles/paths only, nothing read or used):
`isospectral-two-point-planar-crystals-are-congruent`,
`identical-atomic-surroundings-radius-below-ten-r`,
`delone-set-crystalline-kernel-conjecture`,
`graphene-huckel-peierls-all-minimizers-kekule` (rate limit
hit during this one; no further GitHub queries this
iteration). No bodies/code/diffs/handoffs read or used.

Deep search (`peierls34_search.py`, `peierls34b_search.py`):
exact diagonalisation in the half-filled Sz=0 sector
(L=4 dim 36, L=8 dim 4900), with the full-Fock ground sector
checked to be half-filled Sz=0 for L=4 at twelve random
(t, U) choices; uniform t=1, U=0 ground energies -4 (L=4)
and -(4+4 sqrt2) approx -9.656854 (L=8) as sanity checks.
For six parameter choices (U,k,a) = (1,1,1), (4,1,1),
(1,0.1,1), (4,0.1,1), (8,0.5,1), (2,2,0.5) at each of
L=4 and L=8, multi-start general optimisation over t >= 0
matched the two-parameter alternating optimum to below
2e-9 in total energy, with alternating minimisers in every
case. Consistent with the conjecture at these sizes; finite
exact diagonalisation proves nothing for general L, U, k, a.

Proved in `PeierlsHubbardSubcases.lean`: alternating pattern
period two, even/odd values, nonnegativity, uniform case,
swap; elastic energy nonnegativity, alternating values at
L=4 and L=8, uniform zero; two-bond elastic decomposition;
Hubbard diagonal factor values/bounds +-1/4; per-bond
completing-the-square lower bound; abstract total-energy
lower bound from a ground-energy shadow; elastic
symmetrisation identity on four bonds and a conditional
symmetrisation criterion (hypothesis is the difficulty, since
concavity of lambda0 points the other way); concavity
midpoint shadow; uniform-point energy shadow; scaling
shadow; Fock/sector dimensions 256, 65536, 36, 4900;
uniform-energy and search windows; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem34.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-three
printed theorems, `[propext]` for `fock_dims`, none for
`scale_arithmetic`. Early runs proof-script errors only
(Even-numeral simp form, matrix-index instance form replaced
by an explicit four-bond function, sum-rewrite form,
symmetrisation factor corrected from k/2 to k with the
criterion allowance corrected from k/4 to k/2, sqrt2 window
tightened), fixed with no statement weakening beyond that
disclosed factor correction, those runs' sorryAx not
claimed; lake by elan path from the main snapshot.

Entry 624 QUEUED behind 623; no posting/card attempted,
nothing upstream. Next entry 625. Skip
peierls-hubbard-antiaromatic-rings-bond-alternation as a
fresh attempt without a new alternating-minimiser proof or
counterexample method.
