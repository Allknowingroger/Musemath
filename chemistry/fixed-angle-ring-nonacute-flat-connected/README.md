# fixed-angle-ring-nonacute-flat-connected — non-progress subcases (entry 618)

Left to Solve chemistry iteration 28 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
can every ring with non-acute bond angles move between its
flat shapes? No exact statement was extracted (desk outage,
below); that question is untouched here — no motion between
flat shapes of a three-dimensional ring is constructed or
ruled out.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem28.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--27 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 18 hits, path/repo only, exact-ID
paths being the upstream statement path, a variant reduction
path `reductions/fixed-angle-ring-nonacute-flat-connected.R1.lean`
on upstream main, and a dossier mirror, no `proofs/` path.
Verdict: **variant-crowded at reduction level, no exact-ID
issue, no proof on main by path metadata**; Musemath-only
regardless. Dropped crowded candidates on metadata only:
`helium-hartree-fock-ground-state-unique` and
`molecular-ground-state-density-strictly-positive` (variant
proof paths on upstream main), and
`execution-bounded-crn-polylog-time` (exact-ID review title
seen, title only, nothing read or used; its all-of-GitHub
search then hit a GitHub 403 rate limit and that search scope
was stopped — no further GitHub queries this iteration; the
chosen problem's search had already completed). No
bodies/code/diffs/handoffs read or used.

Deep search (`fixedring28_search.py`): exact enumeration of
planar equilateral flat sign patterns (turn `τ = π - φ`,
closure of directions and positions). Valid flat patterns:
`n=4, φ=90°`: 2; `n=8, φ=90°`: 18; `n=10, φ=120°`: 10;
`n=10, φ=108°`: 12; `n=12, φ=120°`: 22; `n=12, φ=90°`: 200;
regular polygons `n=3..12` exactly the two orientations.
Single sign flips never preserve validity in these tables
(consistent with the proved winding obstruction).
`fixedring28b_search.py`: random dihedral closure solving in
3D (300 starts each) found closure solutions 3/300 at
`n=6, φ=120°` (near-flat, flatness min `3.62e-05`),
234/300 at `n=8, φ=90°`, 297/300 at `n=8, φ=120°`,
286/300 at `n=10, φ=120°`, 260/300 at `n=10, φ=108°`,
275/300 at `n=12, φ=90°`, none near-flat outside `n=6` in
the sampled solutions. No motion between flat shapes and no
disconnected example found; sampled closure counts are not
connectivity evidence.

Proved in `FixedRingSubcases.lean`: planar unit directions and
adjacent-edge dot `cos τ`; non-acute bond angle iff turn
`τ ≤ π/2`, with `cos τ, sin τ ≥ 0` and adjacent dot
nonnegative; bond cosine `(-u)·v = cos φ`; two-edge squared
distance `2 + 2cos τ`, at least `2` for non-acute rings, at
most `4`, right-angle value `2`, straight value `4`; flat
sign patterns number `2^m`, mirror flip involution; total-turn
bound; winding constraint `4|k| ≤ n` for turn at most `π/2`;
single sign flip changes total turn by `2τ ∈ (0, 2π)` and so
cannot preserve winding; regular `n`-gon bond angle non-acute
for `n ≥ 4`, turn `2π/n`; square/hexagon/octagon turns;
closure partial-displacement equality; coordinate displacement
bound; continuity sign-change shadow; search-value ordering;
scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem28.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-eight
printed theorems and `[propext, Quot.sound]` for `flip_flip`.
Early run proof-script errors only (dot-product ring identity
form, turn unfolding in the bond-cosine goal, `gcongr` form in
the total-turn bound, `mul_le_mul_left` signature in the
winding bound), fixed with no statement weakening, that run's
sorryAx not claimed; lake by elan path from the main snapshot.
Entry 618 QUEUED behind 617, no posting/card attempted;
nothing upstream. Next entry 619.
