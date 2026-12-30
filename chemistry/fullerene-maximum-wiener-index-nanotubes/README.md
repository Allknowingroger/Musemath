# fullerene-maximum-wiener-index-nanotubes — non-progress subcases (entry 638)

Left to Solve chemistry iteration 48 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): which fullerene is the
most stretched out — the nanotube formula for the largest
Wiener index. This is a File entry whose checker is not
ready, so it cannot be settled on the desk; a verified Lean
subcase is not a settlement, and "proof accepted · statement
being verified" elsewhere is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-47 done/dropped problems. No working lease,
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

Deep search (`wiener48_search.py`, `wiener48b_search.py`):
the (5,5) armchair nanotube fullerene was built from the
C60 fivefold layer pattern (layers 5,5, then belts of ten
with even-odd dimers and alternating cross-matching shifts,
then 5,5), giving C(60+10m) for m extra belts. Wiener
indices: C60 8340 (transmission 278, matching the known
C60 value), C70 12375, C80 17340, C100 30580, C120 48820,
C180 141540, C320 682220; diameter 9+m throughout. The
values are a parity quasi-polynomial in m (third
differences 800 in steps of two belts) with leading shadow
coefficient W ~ n^3/60; the C60 endpoint is exceptional in
the even sequence. Comparison families: Goldberg spherical
fullerenes C80 17600, C180 135120, C320 571620; random
fullerenes by dual-triangulation edge flips, C80 twelve
samples 17403..17500 and C180 eleven samples
134446..134870; the wider (6,6) tube at common orders is
below the (5,5) tube (C120 48396 < 48820, C180
135816 < 141540, C240 287916 < 308060). Notably at C80 the
(5,5) tube (17340) is below Goldberg (17600) and below
every random sample, so that tube is not maximal at C80;
by C180 it is above every comparison family sampled. No
maximality proof and no general nanotube formula for the
maximum found.

Proved Lean subcases, explicitly non-progress
(`FullereneWienerSubcases.lean`): transmission bounds
`n - 1 ≤ t i ≤ (n - 1) * D`; ordered Wiener sum bounds
`n * (n - 1) ≤ wiener2 ≤ n * ((n - 1) * D)` and trapping
between uniform transmission bounds; fullerene Euler
arithmetic forcing twelve pentagons and `2h = n - 20`;
nanotube layer count `60 + 10m` and diameter shadow
`n = 10 * diameter - 30`; cubic Moore shell sum
`3 * (2 ^ D - 1)`; path Wiener formula and recurrence;
odd/even parity nanotube Wiener formulas fitted in search,
recorded as arithmetic shadows with values checked;
leading coefficients `1/60` versus path `1/6`; search
comparisons and scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem48.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for seventeen
printed theorems and `[propext]` for two; lake by elan path
from the main snapshot. Early runs had proof-script errors
only (odd-parity value at k=6 misstated, natural-division
parsing in the scale window, unused simp arguments),
fixed with no statement weakening; those runs' sorryAx is
not claimed.

Entry 638 QUEUED behind 637, no posting/card attempted;
nothing upstream. Next entry 639.
Skip `fullerene-maximum-wiener-index-nanotubes` as a fresh
attempt without the exact posed statement or a new
maximality proof method.
