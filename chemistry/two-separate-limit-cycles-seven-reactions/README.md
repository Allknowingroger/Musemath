# two-separate-limit-cycles-seven-reactions — non-progress subcases (entry 615)

Left to Solve chemistry iteration 25 (algebraic limit cycles / CRN
chaos cluster, user steer 2026-12-30). Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem
(whether seven reactions between two species can sustain two
separate oscillations), which is untouched. Two-layer status
caveat: a verified Lean subcase is not a settlement of the posed
chemistry problem, "proof accepted · statement being verified"
elsewhere in the cluster is not settled chemistry, and this is a
File entry whose checker is not ready, so it cannot be settled on
the desk. Chaos-definition audit: this is a planar problem, where
Poincaré--Bendixson (not proved here) would rule out chaos for
bounded trajectories; sensitive dependence and Devaney chaos are
recorded only as distinct predicates, neither settled here.

Scouting: remaining cluster candidates after chem1--24 were the
two File entries chem-chaos-proof-cs16 and
two-separate-limit-cycles-seven-reactions (all other cluster
entries done, crowded-dropped, already_solved, or not_available
in earlier iterations). Chosen
two-separate-limit-cycles-seven-reactions from stored catalogue
ID/title metadata (known fields not printed). Explicit desk
attempts for both File candidates, the chosen problem, and one
retry all returned `not_available`, no lease identifier saved
(leaseschem25.log); no working lease, PLAN/result notes, or
release were possible. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 5 hits, path/repo only, none with
the exact ID in path or repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main
by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`twocycle25_search.py`): generalised Brusselator
family (extra `y²`, `x³`, `y`, `xy` reaction terms), 1500 random
systems × 8 initial conditions, RK4 to T=160; 98 systems
oscillated from every initial condition, 7 flagged by a crude
two-cluster test, but inspection showed continuous centre spread
from slow relaxation transients, not two distinct cycles.
Sparse random boundary-invariant cubic systems, 2500 × 6 initial
conditions: 9 oscillated, no two-cluster candidate.
`twocycle25b_search.py`: Brusselator plus `x³` sink scanned
around its Hopf curve, 1200 systems × 8 initial conditions
including near-equilibrium starts; 638 oscillated, 2 flagged,
both single cycles with slow growth from small starts. No
two-cycle example and no impossibility proof found.

Proved in `TwoCyclesSubcases.lean`: seven-reaction mass-action
term nonnegativity and face vanishing; boundary inward-pointing
shadows; total-conservation shadow (components sum to zero, and
`x + y` has derivative zero along solutions); Brusselator face
values, component sum `a - x`, equilibrium `x = a` forced and
`(a, b/a)` attained, Jacobian trace `b - 1 - a²`, determinant
`a²`, Hopf condition `b = 1 + a²`; Dulac-multiplier identity for
the seven-slot template (the `xy` coefficient of `P` and the
`xy, x²y` coefficients of `Q` cancel in the numerator) and its
sign shadow; return-map displacement strictly antitone implies
at most one cycle radius; nested-annulus squared-radius gap;
Liénard energy identity and sign; Harnack oval values 4 and 11;
monomial slots 6 and 10; seven reactions into six quadratic
slots share a slot; chaos-audit predicates (Devaney implies
sensitive); scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem25.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-seven
printed theorems and none for `harnack_values`,
`monomial_slots`, `scale_window`. Early runs proof-script errors
only (unfold of both Brusselator components in one tactic block,
unused-variable warnings), fixed with no statement weakening,
those runs' sorryAx not claimed; lake by elan path from the main
snapshot.
Entry 615 QUEUED behind 614, no posting/card attempted; nothing
upstream. Next entry 616.
