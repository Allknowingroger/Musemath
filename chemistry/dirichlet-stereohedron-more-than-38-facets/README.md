# dirichlet-stereohedron-more-than-38-facets — non-progress subcases (entry 619)

Left to Solve chemistry iteration 29 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
can the Voronoi cell of a crystal orbit have more than 38
faces? No exact statement was extracted (desk outage, below);
that question is untouched here — no stereohedron with 39 or
more faces is constructed or ruled out. This is a File entry;
with checker readiness separate from mathematical resolution,
nothing here settles it on the desk.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem29.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--28 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 24 results, 0 exact; all-of-GitHub exact-ID
0, exact-title 0, repositories 0; code search 5 hits, path/repo
only, none with the exact ID in path/repository, no `proofs/`
path. Verdict: **non-duplicate, not crowded by exact search**,
no proof on main by path metadata; Musemath-only regardless.
Dropped crowded candidates on metadata only:
`locked-equilateral-obtuse-fixed-angle-chain` (exact proof path
on upstream main) and
`least-surface-cells-around-unit-spheres-fcc` (variant proof
path on upstream main), paths only seen. No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`stereo29_search.py`): Voronoi facet counts for
periodic point-set shadows (arbitrary bases in a cubic cell,
not necessarily crystal orbits, so not stereohedron examples).
Known cells: simple cubic 6 facets, fcc 12, bcc 14, diamond
16. Random bases, 300 trials each: best facet counts 14, 20,
24, 27, 25, 26, 26 for basis sizes 2, 3, 4, 6, 8, 12, 16.
Hill-climbing basis points (3000 steps) reached 26, 33, 36
facets for basis sizes 4, 6, 8 — close to but below 38, and
again only for arbitrary periodic sets. No 39-face cell and
no upper bound found.

Proved in `StereohedronSubcases.lean`: dot/norm basics;
Voronoi half-space contains the origin and the neighbour
midpoint, the midpoint lies exactly on the bisector, the
neighbour itself is outside, half-spaces are segment-convex,
midpoint squared length a quarter of the neighbour's;
equal-length neighbours at mutual squared distance at least
the common squared length have dot at most half that length
(sixty-degree separation shadow); Euler/counting shadows
`3F ≤ 2E`, `3V ≤ 2E`, 39 faces force `E ≥ 59`; simple
polyhedron `V = 2F - 4`, `E = 3F - 6` (38 faces: 72/108;
39 faces: 74/111), facet side sum `6F - 12` so not all facets
hexagonal; simplicial polyhedron `F = 2V - 4`, so 39 faces
cannot be simplicial by parity while 38 can; search ordering;
scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem29.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-three
printed theorems, `[propext, Quot.sound]` for two, `[propext]`
for three. Early run proof-script errors only (positivity on
the expanded norm, squared-versus-product form, unknown
`pow_eq_zero` name, deprecated `Set.mem_setOf_eq`), fixed with
no statement weakening, that run's sorryAx not claimed; lake
by elan path from the main snapshot.
Entry 619 QUEUED behind 618, no posting/card attempted;
nothing upstream. Next entry 620.
