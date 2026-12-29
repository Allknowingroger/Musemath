# CS result: path-query-determinacy-union-views (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(decidability of determinacy of `qₖ` by union-of-path views for
small `k`, open).
Proved: `q_{a+b} = q_a ∘ q_b`; determinacy closed under addition
of lengths, so a singleton view `{d}` determines every `q_{md}`;
adding views preserves determinacy and determinacy of each length
in `T` determines `q_T`; if every view meets every residue class
modulo some `d ≥ 2` the views determine no `qₖ` (`k ≥ 1`,
directed `d`-cycle versus complete digraph); if every view length
exceeds `k ≥ 1` the views do not determine `qₖ` (directed path
versus empty graph).
Search (double thinking time): exhaustive determinacy over all
directed graphs on 2–3 vertices (18 view families, `k ≤ 4`) and
all 4-vertex graphs for the apparently determined cases — every
survivor is a singleton view or a composition; random-graph
signature search (60,000 graphs, `n = 5..8`) found counterexamples
for six further families at the next lengths.  No decidability
route found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext, Quot.sound] / none /
[propext, Classical.choice, Quot.sound] as printed per theorem.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 446 QUEUED behind 445.
