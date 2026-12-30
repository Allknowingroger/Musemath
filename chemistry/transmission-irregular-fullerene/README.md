# transmission-irregular-fullerene — non-progress subcases (entry 637)

Left to Solve chemistry iteration 47 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): is there a fullerene in
which every atom has a different total distance to the
others? This is a File entry whose checker is not ready, so
it cannot be settled on the desk; a verified Lean subcase is
not a settlement, and "proof accepted · statement being
verified" elsewhere is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-46 done/dropped problems. No working lease,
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

Deep search (`transmission47_search.py`,
`transmission47b_search.py`, `transmission47c_search.py`):
symmetric families collide heavily — C20 dodecahedron and
C60 truncated icosahedron have one distinct transmission
(50 and 278), Goldberg (2,0) C80 one (440), (3,0) C180
three distinct (range 1474..1530), (4,0) C320 four
distinct (3492..3680). Random fullerenes were sampled by
edge flips in the dual triangulation (degrees returning to
twelve 5s, rest 6): C80 reached 41 distinct transmissions
(spread at most 61, below the necessary 79), C180 reached
111 distinct with spread 191, already above the necessary
179, and C320 reached 229 distinct with spread 545.
Disclosures: a first script used GP(5,2) (Petersen, not
the dodecahedron) and a 120-point coordinate set for C60,
both discarded and replaced; its flip annealing wandered
to defect 40-56 and found no fullerene state, replaced by
the incremental-cost version reported here. No
transmission-irregular fullerene and no impossibility
proof found; spread alone is not the obstruction at C180.

Proved Lean subcases, explicitly non-progress
(`TransmissionFullereneSubcases.lean`): transmission bounds
`n - 1 ≤ t i ≤ (n - 1) * D`; all-distinct transmissions in
a width-`s` window force `n ≤ s + 1` (spread at least
`n - 1`); adjacent transmissions differ by at most
`n - 2` (endpoint terms cancel); adjacent transmission
sum parity equals `n` in the bipartite shadow;
automorphisms preserve transmission, so symmetric vertices
collide; fullerene Euler arithmetic forces twelve
pentagons, `2h = n - 20`, `n` even and at least 20; cubic
shell sum `3 * (2 ^ D - 1)`; search and scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem47.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for eleven
printed theorems, `[propext, Quot.sound]` for four, none
for two; lake by elan path from the main snapshot. Early
runs had proof-script errors only (endpoint absolute-value
bound, card/cast forms, ZMod 2 simplification, Even
witness form), fixed with no statement weakening; those
runs' sorryAx is not claimed.

Entry 637 QUEUED behind 636, no posting/card attempted;
nothing upstream. Next entry 638.
Skip `transmission-irregular-fullerene` as a fresh attempt
without the exact posed statement or a new construction
or impossibility method.
