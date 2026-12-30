# cubic-eight-circulant-nut-graph — non-progress subcases (entry 648)

Left to Solve chemistry iteration 58 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): is there a cubic nut graph
with a cyclic symmetry having eight atom orbits? No such graph
is constructed here and impossibility is not proved; the exact
posed symmetry convention is unpinned. This is a File entry
whose checker is not ready, so it cannot be settled on the
desk; a verified Lean subcase is not a settlement, and "proof
accepted · statement being verified" elsewhere is not settled
chemistry.

Scouting: desk batch a returned two `steps_paused` errors, no
lease identifier saved (`leaseschem58.log`), dealing stopped
under the two-consecutive-outage rule, no explicit-lease probe
spent; no working lease, PLAN/result notes, or release were
possible. The stored catalogue is otherwise exhausted apart
from done problems, candidates previously dropped as
crowded/already-solved, and File entries; this problem was set
aside in iteration 12 solely after its GitHub search hit a 403
rate limit with crowding partly unverified, and was revisited
now with a fresh search (below). Disclosure: a catalogue
`known` field seen in an earlier iteration contains an
explicit degree-4 formula for a sibling entry; it was not used
or copied, and `known` fields were not printed in this
iteration (catalogue refresh extracted ID/title/check/status
only).

GitHub search of all of GitHub, exact ID/title, metadata only
(programmatically filtered): upstream exact-ID 0, all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 6 hits,
path/repo only, none exact, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata. Musemath-only regardless. No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`nut58_search.py`, `nut58b_search.py`,
`nut58c_search.py`): cubic circulant graphs `C_n(a, n/2)` for
even `n ≤ 200` never have nullity one; generalised Petersen
graphs (`n ≤ 80`) never have nullity one. Cyclic voltage lifts
of random cubic multigraph quotients on eight vertices
(12 edges; orbit size `m = 2..12`, 2000 trials each, 20000
lifts): nullity one occurred 128–315 times per `m`, but the
kernel vector always vanished somewhere (best minimum entry
below `6e-15`), so no nut lift was found. This matches the
quotient reduction: a one-dimensional kernel forces the
symmetry to act by `±1`, descending to an eight-vertex cubic
quotient (signed in the alternating case) with a nowhere-zero
kernel vector; sampled labelled cubic multigraph quotients
(52758 distinct) and signed quotients (68933 distinct) with
nullity one (8494 and 6621 respectively) were never nut.
Disclosure: a first lift search used only 8 base edges
(degree-two shadow) through a range bug; it was discarded and
replaced by the corrected 12-edge search above. No posed
example and no impossibility proof found.

Proved subcases, explicitly non-progress
(`CubicEightNutSubcases.lean`): eight-orbit vertex/edge
counting (`8m` vertices, `12m` edges; quotient 8 vertices,
12 edges); real symmetry eigenvalue `±1`, and `1` for odd
order; orbit-constant and orbit-alternating kernel shadows;
neighbours of both signs at every vertex; scaling/negation;
max/min neighbour signs; sign-count exclusions `p = 1, 7` and
the `p = 2` end count; circulant zero-eigenvalue condition
`|cos θ| = 1/2`; bipartite signing obstruction; search scale
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem58.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms subsets of
`[propext, Classical.choice, Quot.sound]` for all twenty-four
printed theorems (one with none). Early run proof-script
errors only (deprecated `push_neg`, `Ne.symm` directions,
scaling/signing cancellation forms), fixed with no statement
weakening, that run's sorryAx not claimed; lake by elan path
from the main snapshot.

Queue: entry 648 behind 647. Skip `cubic-eight-circulant-nut-graph` henceforth without
the exact posed definitions or a new construction /
impossibility method (in particular a proof or refutation of
the eight-vertex quotient obstruction). Next entry 649.
