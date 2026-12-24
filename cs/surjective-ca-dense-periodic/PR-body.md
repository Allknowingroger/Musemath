# CS result: surjective-ca-dense-periodic (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(Blanchard–Boyle: must periodic points of a surjective 1D
cellular automaton be dense?).  Proved: periodic points are
dense for the identity, for every iterate of the shift, and
for any map some positive iterate of which is the identity;
every configuration has a spatially periodic extension
agreeing on any prescribed window; a radius-one CA commutes
with the shift; on a finite configuration space a surjective
map is bijective and every point is periodic.
Search (double thinking time): exactly 30 surjective binary
radius-one rules (balanced preimage counts, lengths 1..8);
exact temporal-periodic configurations of period dividing
p ≤ 10 via de Bruijn-graph pruning (initial outdegree-only
pruning discarded and rerun) cover all window patterns to
width 13 (linear/complement rules, p ≤ 7), width 10, 8, 7
or 6 for the rest, the width-6 rules reaching width 8 at
p ≤ 12; ring cycle configurations (periods m ≤ 16) cover
width 12 for 22 rules, width 10 for 8.  No counterexample,
no general proof route.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms none / [propext] / [propext, Quot.sound] /
[propext, Classical.choice, Quot.sound].  Crowding
unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream
(no fork); Musemath entry 433 QUEUED behind 432.
