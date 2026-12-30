# shorter-lattice-knot-up-to-eight-crossings — non-progress subcases (entry 646)

Left to Solve chemistry iteration 56 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): find a lattice knot
shorter than the record table, for knot types up to eight
crossings. The record table, the knot types in scope, and the
exact lattice convention are unpinned here; no
shorter-than-record example is claimed. This is a File entry
whose checker is not ready, so it cannot be settled on the
desk; a verified Lean subcase is not a settlement, and
"proof accepted · statement being verified" elsewhere is not
settled chemistry.

Scouting: desk batches a/b each returned two `steps_paused`
errors, no lease identifier saved, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
no working lease, PLAN/result notes, or release were
possible. A first candidate,
`conduction-class-icx-nullity-two-or-more`, was dropped after
a GitHub connector search returned an issue body for sibling
conduction problems (icc/ixc nullity-one) in its results;
reading stopped at once, the body was not used or copied,
and the candidate was abandoned to avoid contamination.
Chosen instead from stored catalogue ID/title metadata,
avoiding chem1-55 done/dropped problems. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only (programmatically filtered): upstream exact-ID 2
returned, 0 exact title; all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 5 hits, path/repo
only, none exact, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. Apart from
the dropped candidate's sibling issue body disclosed above,
no bodies, code, diffs, or handoffs were read or used; no
rate limit hit. (An initial unauthenticated API probe of the
dropped candidate returned 401 on code search; the connector
search above is the verdict of record for the chosen
problem.)

Deep search (`latticeknot56_search.py` …
`latticeknot56f_search.py`): self-avoiding polygons on the
cubic lattice enumerated with first step fixed to `+x`:
lengths 4, 6, 8, 10, 12, 14, 16, 18 gave 2, 6, 22, 86, 332,
1306, 5114, 21706 polygons. Knot determinant computed from
a generic-projection diagram colouring matrix (square and
box-loop unknots gave determinant 1). Crankshaft/pivot
annealing at lengths 24 and 30 only ever saw determinant 1
(local moves preserve knot type, disclosed). Torus-knot
discretisation gave a trefoil-shadow polygon of length 52
(determinant 3, 3 projection crossings), a cinquefoil-shadow
polygon of length 66 (determinant 5), and a `T(3,4)` polygon
of length 76 (determinant 3); determinant-preserving
shortcutting with corner-flip/crankshaft escapes shortened
the trefoil polygon to length 26 (determinant 3). An
unrestricted shortcutting run collapsed the trefoil polygon
to an unknot square and a cinquefoil seed was mistranscribed
(odd length, invalid); both discarded and disclosed. No
record-beating polygon and no minimality proof found; the
record table itself is unpinned here.

Proved Lean subcases, explicitly non-progress
(`LatticeKnotSubcases.lean`): unit-step Manhattan distance,
distinctness and symmetry; colour parity flips at each step;
walk colour congruence and even length of a closed lattice
walk; axis step-count parity, extent and bounding-box
bounds, spanning length at least six; crossing-pair,
writhe and colouring-parity arithmetic; the explicit
26-step polygon verified in Lean to have length 26, distinct
vertices, unit adjacent steps including closure, and
bounding box `x,y ∈ [-1,2]`, `z ∈ [0,1]`; enumeration counts
and search scale arithmetic; `main_subcase`. The polygon's
knot type is not proved in Lean.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem56.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms subsets of
`[propext, Classical.choice, Quot.sound]` for all twenty-six
printed theorems (five with none); lake by elan path from
the main snapshot. Early runs proof-script errors only
(unused tactic, parity witness form, cast/associativity in
the walk congruence, `over` keyword, missing decidable
instance for the step check, colouring-parity witness
direction), fixed with no statement weakening, those runs'
sorryAx not claimed.

Entry 646 QUEUED behind 645, no posting/card attempted;
nothing upstream. Next entry 647.
Skip `shorter-lattice-knot-up-to-eight-crossings` as a fresh
attempt without the exact record table and posed conventions
or a new lattice-knot construction/minimality method.
