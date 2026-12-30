# finite-second-moment-wannier-basis-chern-trivial — non-progress subcases (entry 630)

Left to Solve chemistry iteration 40 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk returned
`steps_paused`): do localized Wannier functions with finite
second moment rule out a Chern insulator without periodicity?
That problem is untouched here: no Wannier basis, band
projection, or Chern number in the posed setting is
formalised, and nothing is proved about whether finite second
moment forces Chern triviality there.

Scouting: desk batches a and b each returned two
`steps_paused` errors, no lease identifier saved, dealing
stopped under the two-consecutive-outage rule; no working
lease, PLAN/result notes, or release were possible. Chosen
from stored catalogue ID/title metadata, avoiding chem1–39
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: one candidate was searched first and dropped as
review-crowded on an exact-ID review title only
(`three-orbital-density-current-representability`, title
claiming the problem settled affirmatively; title only seen,
nothing read or used; a first attempt at that search was
interrupted by a service restart and was rerun once). For
the chosen problem: upstream exact-ID 2 results, 0 exact;
all-of-GitHub exact-ID 0; exact-title 0; repositories 0;
code search 11 hits, path/repo only, exact-ID paths being
the upstream statement path and a dossier mirror, no
`proofs/` path. Verdict: **non-duplicate, not crowded by
exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read
or used, no rate limit hit.

Deep search (`wannier40_search.py`, Qi–Wu–Zhang two-band
model, Fukui–Hatsugai–Suzuki Chern numbers, Wilson-loop
winding, gauge-invariant spread shadow
`Ω_I = (2π)^-2 ∫ Tr g`): Chern 0 at `m = -3, -5/2, 3` with
`Ω_I ≈ 0.039, 0.068, 0.039`; Chern `-1` at `m = -1` and
`+1` at `m = 1/2, 1, 3/2` with `Ω_I ≈ 0.227, 0.286, 0.227,
0.194`, all above `1/(2π) ≈ 0.159` and finite — so the
gauge-invariant spread shadow alone does not obstruct a
Chern phase, and the posed basis question is genuinely
stronger. Wilson-loop winding matched the Chern number in
every case; gap closings at `m = -2, 0, 2` confirmed on the
grid. SSH shadow: Zak phase `0` for `v > w`, `π` for
`w > v`. No proof or counterexample for the posed problem
was found.

Proved in `WannierChernSubcases.lean`: spread nonnegativity,
second-moment expansion, variance at most raw second moment,
Chebyshev tail shadow and quantitative tail bound,
translation invariance and quadratic scaling of spread,
zero spread when concentrated, spread additivity over
directions, finite-grid metric-dominates-curvature sum,
Chern lower bound `2π|C|` on summed metric trace, spread
shadow bound `Ω ≥ |C|/(2π)` and strict positivity for
nonzero Chern number, orientation sign flip, Wilson winding
magnitude at least `2π`, Zak quantisation to half-integer
centre, exponential-localisation moment bound (partial
second moments at most 6, exact tail), Qi–Wu–Zhang
half-gap nonnegativity and gap-closing points, search-value
ordering, Chern table, scale arithmetic, `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem40.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for twenty-one
printed theorems, [propext] for one, none for two.
Early runs proof-script errors only (constructor nesting,
cast-abs direction, `Int.one_le_abs` name, tail cast and
field_simp form, simp residue), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan
path from the main snapshot.

Entry 630 QUEUED behind 629; no posting/card attempted,
nothing upstream. Next entry 631. Skip
finite-second-moment-wannier-basis-chern-trivial as a fresh
attempt without a new Wannier-basis construction or
Chern-obstruction method in the posed setting.
