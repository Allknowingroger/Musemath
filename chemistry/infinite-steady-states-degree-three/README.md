# infinite-steady-states-degree-three — non-progress subcases (entry 634)

Left to Solve chemistry iteration 44 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): infinitely many steady
states in a weakly reversible system of degree three.
Whatever extra constraints the posed problem carries
(species count, stoichiometric class, isolation,
deficiency, a named system) are untouched here. This is a
File entry whose checker is not ready, so it cannot be
settled on the desk; a verified Lean subcase is not a
settlement, and "proof accepted · statement being
verified" elsewhere is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-43 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 0, all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 5 hits,
path/repo only, none with the exact ID in path/repository,
no `proofs/` path. Verdict: **non-duplicate, not crowded
by exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies, code, diffs, or
handoffs were read or used, no rate limit hit.

Deep search (`steadystate44_search.py`,
`steadystate44b_search.py`): the 9 nonempty two-species
complexes of total degree at most 3 give 36 reversible
pairs, each with a positive detailed-balance curve in log
coordinates and deficiency `2 - 1 - 1 = 0`. For the pair
`2A + B ⇌ A + 2B` the positive steady line meets each
stoichiometric class once, with Jacobian eigenvalues
`0` and `-30t²` at `(3t, 2t)` for rates `2, 3` (transverse
attraction, no hyperbolicity). Detailed-balance log-set
dimension over random pair sets falls from always 1 for
one pair to mostly 0 from two pairs on (308/2000 still
dimension 1 at two pairs, 2/2000 at five), so extra pairs
generically isolate positive steady states in this shadow.
A three-species cyclic analogue has the diagonal ray
steady with transverse eigenvalues `-3t²` (double).
Random-network `fsolve` counts were not claimed (continuum
and rounding artefacts; overflow warnings disclosed in
the run). No verdict on the posed problem.

Proved Lean subcases, explicitly non-progress
(`SteadyStateSubcases.lean`): field as monomial difference
`k₂xy² - k₁x²y`; conservation; degree-three homogeneity
and steady cone; boundary axes steady; positive steady
states exactly the line `k₂y = k₁x`, parametrised
injectively (infinitely many in this shadow), none
isolated along the line; field sign off the line; ratio
form; unique intersection with each stoichiometric class
`x + y = c` and that point steady; Jacobian determinant
identically zero, trace on the line
`-k₁k₂(k₁+k₂)t²`, negative for positive rates; detailed
balance implies steady and conversely for a single pair;
single-pair deficiency zero; three-species cyclic field
conservation, diagonal steady ray, homogeneity; scale
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem44.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-three
printed theorems and none for three. Early runs
proof-script errors only (positivity on a disequality
goal, linear-combination signs, unused variable), fixed
with no statement weakening, those runs' sorryAx not
claimed; lake by elan path from the main snapshot.

Entry 634 QUEUED behind 633, no posting/card attempted;
nothing upstream. Next entry 635.
Skip `infinite-steady-states-degree-three` as a fresh
attempt without the exact posed constraints or a new
method.
