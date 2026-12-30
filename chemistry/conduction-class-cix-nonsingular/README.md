# conduction-class-cix-nonsingular — non-progress subcases (entry 632)

Left to Solve chemistry iteration 42 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted): can a closed-shell
molecule conduct between all odd-distance atoms, insulate
between all even-distance atoms, and be mixed on single atoms?
That problem is untouched here: no posed definition of
conduction, distance, or closed shell is formalised, and
nothing is proved about molecules in the posed setting.
This is a File entry in the catalogue, so it cannot be
settled on the desk while its checker is not ready; a
verified Lean subcase is not a settlement.

Scouting: desk batch a dealt two already done/dropped
problems (`ionization-energy-exceeds-electron-affinity`,
chem2 done; `lennard-jones-space-ground-state-hcp`, dropped
crowded in chem31), both scout leases released ok=True;
batch b returned two `steps_paused` errors, dealing stopped
under the two-consecutive-outage rule, no explicit-lease
probe spent. Chosen from stored catalogue ID/title metadata,
avoiding chem1–41 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration contains
an explicit degree-4 formula for a sibling entry; it was not
used or copied, and `known` fields were not printed in this
iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: a first candidate,
`decoupled-molecules-bidegree-four-three-root-count`, was
searched and also non-duplicate (upstream/all/title/
repositories 0, code 6 hits none exact, no `proofs/` path)
but not chosen as the less tractable shadow. Chosen problem:
upstream exact-ID 1 result, 0 exact; all-of-GitHub exact-ID
0, exact-title 0, repositories 0; code search 5 hits,
path/repo only, none with the exact ID in path/repository,
no `proofs/` path. Verdict: **non-duplicate, not crowded by
exact search**, no proof on main by path metadata;
Musemath-only regardless. No bodies, code, diffs, or
handoffs were read or used, no rate limit hit.

Deep search (`conduction42_search.py`, exact rational
inverses; conduct = inverse entry nonzero, mixed diagonal =
some diagonal zero and some nonzero): structured families
23 nonsingular connected examples — complete graphs all
odd-distance entries nonzero with diagonal all nonzero,
even cycle C10 odd 50/50 nonzero, even 40/40 zero, diagonal
all zero, C6 odd 18/18, even 12/12 zero, diagonal all zero,
path P4 odd only 6/8 (middle edge insulates). Random graphs
32000 trials, 14461 nonsingular connected, **0** with the
full mixed-diagonal pattern. Bounded follow-up
(`conduction42b_search.py`; a first version timed out at
280s with no output and was replaced): exhaustive labelled
graphs n=4 (25 nonsingular connected) and n=5 (258) contain
no full mixed example, best mixed defect counts 8 and 4;
annealing n=8/10/12 best mixed defect counts 6/8/26. No
posed example or impossibility proof was found.

Proved Lean subcases, explicitly non-progress
(`ConductionCixSubcases.lean`): conduct/insulate dichotomy;
mixed diagonal forces at least two vertices; sign-flipped
inverse identity `A * flip s M = -1` and `flip s M = -M`
under a bipartite signing, hence same-sign and diagonal
entries insulate and a mixed diagonal is impossible in the
bipartite case (contrapositive: mixed diagonal allows no
bipartite signing); some neighbour conducts back from the
diagonal equation; transpose of the inverse of a symmetric
matrix is itself; nonzero rescaling preserves the zero
pattern; abstract odd/even pattern shadows; triangle inverse
all-conducting and not mixed; path-on-four inverse with
diagonal insulating, middle edge insulating, endpoints
conducting, not mixed; six-cycle/search/scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem42.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-seven
printed theorems and `[propext]` for `scale_window`. Early
runs proof-script errors only (same-sign linarith step,
noncomputable definition, unused simp/tactic/variable
warnings, deprecated push_neg), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan
path from the main snapshot.

Entry 632 QUEUED behind 631, no posting/card attempted;
nothing upstream. Next entry 633.
Skip `conduction-class-cix-nonsingular` as a fresh attempt
without a new mixed-diagonal construction or impossibility
method in the posed setting.
