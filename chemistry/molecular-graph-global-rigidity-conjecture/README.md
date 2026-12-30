# molecular-graph-global-rigidity-conjecture — non-progress subcases (entry 620)

Left to Solve chemistry iteration 30 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
when do bond lengths and bond angles determine a molecule's
shape? No exact statement was extracted (desk outage, below);
that question is untouched here — no characterisation of
globally rigid molecular graphs is proved or refuted.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem30.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--29 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 33 results, 0 exact; all-of-GitHub exact-ID
0, exact-title 0, repositories 0; code search 11 hits,
path/repo only, exact-ID paths being a statement/dossier
mirror, no `proofs/` path. Verdict: **non-duplicate, not
crowded by exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read
or used, no rate limit hit.

Deep search (`rigidity30_search.py`): generic rigidity-matrix
ranks in three dimensions for the graph-square framework
(bond lengths plus bond angles, i.e. distances between atoms
at graph distance at most two), random points. Paths rank
`2n-3 < 3n-6` (never rigid); cycles rigid by rank only up to
`n=6` (rank 12 at `n=6`, 14 < 15 at `n=7`); complete graphs,
3x3 and 3x4 grids, cube, K33, wheels, prisms and two random
cubic graphs on 10 vertices all met rank `3n-6`, most
redundantly (minimum rank after deleting one constraint still
`3n-6`), despite vertex connectivity only 2--3 in several
cases — local rigidity without the connectivity global
rigidity would need. No characterisation found; ranks are
numerical, generic-point only.

Proved in `MolecularRigiditySubcases.lean`: dot/norm/distance
basics; law of cosines at an atom, so bond lengths plus the
angle dot product determine the neighbour--neighbour squared
distance (congruence form and Pythagoras); reflection in a
coordinate plane preserves all squared distances, fixes the
plane and moves an apex (mirror ambiguity); translation and
scaling behaviour; explicit regular tetrahedron with all six
squared distances 8; counting shadows — path `2n-3 < 3n-6`
for `n ≥ 4`, cycle `2n < 3n-6` for `n ≥ 7`, angle counts
1/3/6 at degrees 2/3/4, carbon bond bound `m ≤ 2n` and
counting not obstructed at maximum degree four, redundant
rigidity forces at least `3n-5` constraints, complete-graph
counting; search ordering; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem30.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for sixteen printed
theorems, `[propext, Quot.sound]` for seven, none for three.
Early runs proof-script errors only (positivity form,
sum associativity, rewrite hitting both sides, reflection
numeral, natural-subtraction ring form), fixed with no
statement weakening, those runs' sorryAx not claimed; lake by
elan path from the main snapshot.

Entry 620 QUEUED behind 619; no posting/card attempted,
nothing upstream. Next entry 621. Skip
molecular-graph-global-rigidity-conjecture as a fresh attempt
without a new global-rigidity characterisation method.
