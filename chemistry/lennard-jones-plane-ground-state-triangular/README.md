# lennard-jones-plane-ground-state-triangular — non-progress subcases (entry 617)

Left to Solve chemistry iteration 27 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
does the Lennard--Jones potential give the triangular crystal
as the ground state in two dimensions? No exact statement was
extracted (desk outage, below); that question is untouched
here — no comparison over all planar configurations is proved.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem27.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--26 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 1 result, 0 exact; all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 11 hits, path/repo
only, exact-ID paths being the upstream statement path and a
dossier mirror, no `proofs/` path. Verdict: **non-duplicate,
not crowded by exact search**, no proof on main by path
metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`ljplane27_search.py`): pair potential
`f(r) = r⁻¹² - 2r⁻⁶`, per-particle lattice energies
`(S₁₂a⁻¹² - 2S₆a⁻⁶)/2` optimised over scale `a`
(minimum `-S₆²/(2S₁₂)`), direct summation to radius 60
(tail in `S₆` about `1.4×10⁻⁷`). Triangular lowest of those
tested: `-3.38212331` at `a ≈ 0.990194`; oblique 70°/110°
`-3.06603879`, 80°/100° `-2.76401973`, square `-2.67044265`,
rectangular aspects worse, kagome `-2.28983742`, honeycomb
`-1.81615387`. At unit density triangular `-2.87356132` also
below square `-2.62690253`, kagome `-1.84625973`, honeycomb
`-0.01737497`. No non-triangular configuration beating
triangular and no general lower bound found; only the listed
lattice families were compared.

Proved in `LjPlaneSubcases.lean`: `lj 1 = -1`;
`lj r + 1 = (r⁻⁶ - 1)²`, so `lj r ≥ -1` with equality iff
`r = 1` for `r > 0`; sign (`lj r < 0` iff `r⁶ > 1/2`,
positive for `r⁶ < 1/2`); the `4ε` form at least `-1` with
equality iff `r⁶ = 2`; abstract lattice-sum scale optimisation
(completing-the-square identity, minimum `-S₆²/(2S₁₂)`,
equality iff `x = S₆/S₁₂`); shell energies (triangular six
neighbours `-3`, square/kagome four `-2`, honeycomb three
`-3/2`); coordination shadow (half a finite pair sum at least
minus half the term count); six triangular nearest neighbours
at squared length `1`; triangular cell area `√3/2 < 1`,
density `2/√3 > 1`; search-value ordering; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem27.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-five
printed theorems. Early runs proof-script errors only
(`pow_eq_one` form, unknown inverse-inequality lemma names
replaced by a `t = r⁻⁶` argument, deprecated `push_neg`,
square-root simp form), fixed with no statement weakening,
those runs' sorryAx not claimed; lake by elan path from the
main snapshot.
Entry 617 QUEUED behind 616, no posting/card attempted;
nothing upstream. Next entry 618.
