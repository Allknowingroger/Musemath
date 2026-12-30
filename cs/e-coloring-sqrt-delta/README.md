# e-coloring-sqrt-delta — non-progress subcases (entry 474)

Own explicit definitions, explicitly non-progress; whether
(Δ+1)-colouring in the deterministic LOCAL model can be done
in O(Δ^{1/2−ε} + log* n) rounds is untouched. No sub-√Δ
deterministic algorithm and no matching lower bound is
proved here.

Proved: a colour avoiding at most Δ forbidden colours
exists in Fin (Δ+1), and the list version for a list of
size Δ+1; the greedy step (a vertex whose neighbours use at
most Δ colours always has an available colour); properness
is preserved under removing edges and under injective
relabelling of colours; a proper colouring is injective on
a clique, so a clique has at most Δ+1 vertices when coloured
from Fin (Δ+1), and any proper colouring of K_{Δ+1} is
bijective (all Δ+1 colours are needed); the constant
colouring is proper with no edges; and an output that is a
function of the radius-t view alone is determined by that
view (the LOCAL locality constraint, abstractly).

Side probes (not formalised): randomised iterated greedy
(each uncoloured vertex picks a random colour absent from
its coloured neighbours, conflicts retry) on
union-of-matchings graphs of maximum degree Δ, 60 trials
each, took mean rounds 7.12 / 6.58 / 5.80 / 5.27 / 5.05 /
4.80 / 4.62 / 4.53 / 4.32 / 4.33 / 4.48 for Δ = 2 / 3 / 4 /
6 / 8 / 12 / 16 / 24 / 32 / 48 / 64 (max 15) — far below
√Δ at large Δ, but randomised, so it says nothing about
the deterministic bound. Sequential greedy used mean
6.4 / 9.4 / 14.2 / 21.8 colours at Δ = 8 / 16 / 32 / 64.
Disclosure: a first pairing-model graph generator failed
at Δ ≥ 6 (rejection sampling, division by zero on empty
trials) and was replaced by union of random matchings.
No deterministic algorithm below √Δ and no lower bound
was found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms
[propext, Classical.choice, Quot.sound] for the avoidance,
greedy-step, clique and main theorems, none for
properness monotonicity/relabeling, the edgeless case and
the view-locality theorems. Early runs proof-script errors
only (unbound Δ in the Proper definition, deprecated
push_neg, unused DecidableEq section variable, unannotated
adjacency in the edgeless case), fixed with no statement
change; those runs' sorryAx not claimed; lake by elan path.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/title/repositories, code 8 hits
path/repo (dossier/data/catalogue/atlas mirrors), no
proofs/ path — non-duplicate, not crowded by exact search.
No bodies/code/diffs read. Musemath-only, nothing upstream.
