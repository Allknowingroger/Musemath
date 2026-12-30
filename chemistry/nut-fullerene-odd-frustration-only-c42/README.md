# nut-fullerene-odd-frustration-only-c42 — non-progress subcases (entry 644)

Left to Solve chemistry iteration 54 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): is there just one nut
fullerene with odd frustration? The posed notions of nut
fullerene and frustration are unpinned here. Shadow used:
nut = adjacency nullity one with a nowhere-zero kernel vector;
frustration index = least edges inside the parts of a
bipartition, `|E| - maxcut`. This is a File entry whose checker
is not ready, so it cannot be settled on the desk; a verified
Lean subcase is not a settlement, and "proof accepted ·
statement being verified" elsewhere is not settled chemistry.

Scouting: desk batch a dealt dropped-crowded
`molecular-ground-state-density-strictly-positive` and done
`regular-octahedra-densest-packing-18-19`, batch b dealt
dropped `minimum-wiener-cubic-diameter-plus-one` then
`held_elsewhere`; all three scout leases released ok=True.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-53 done/dropped problems; explicit lease attempt for the
chosen problem returned `not_available` (File entry), so no
working lease, PLAN/result notes, or release were possible.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 1 returned, 0 exact; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5
hits, path/repo only, none with the exact ID in
path/repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. No bodies,
code, diffs, or handoffs were read or used, no rate limit
hit.

Deep search (`nut54_search.py`, `nut54b_search.py`):
symmetric, (5,5)-nanotube C40-C120 and Goldberg C20/C80/C180
fullerenes were none of them nut (nullity 0, or 1 with a
kernel vector vanishing somewhere, or 4 at C20); frustration
indices were even there (6, 8 or 12). Sixteen random C80
fullerenes by dual edge flips were all nullity 0, frustration
8-11 with both parities. Random fullerenes sampled by
stellar subdivision plus flip annealing, 30 each at
C40/C42/C44/C60 and 29 each at C46/C50/C70: exactly one nut
fullerene at C42, frustration index 7 (odd, kernel minimum
0.019873), and exactly one at C44, frustration index 6
(even); no other sampled fullerene was nut. Random cubic
graphs at n=42 (200 trials) were nut 7 times with both
frustration parities, so the fullerene restriction matters
in this shadow. No uniqueness proof and no second odd-
frustration nut fullerene found; the sample is consistent
with the posed claim but does not establish it.

Proved Lean subcases, explicitly non-progress
(`NutFullereneSubcases.lean`): nut-vector basics (nonzero,
neighbour sums vanish, scaling/negation); both signs occur
among the neighbours of every vertex with a neighbour;
bipartite-signing obstruction (a signing taking both values
cannot flip a nut vector to a scalar multiple of itself);
frustration counting and C42 parity (63 edges, odd
frustration iff even cut); pentagon incidence bound
frustration at least 6, so odd frustration at least 7, the
sampled C42 value; bipartite frustration even; random-
partition half bound; fullerene Euler arithmetic
(`n = 20 + 2h`, C42 has 11 hexagons and 63 edges); cubic edge
count; search arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem54.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms subsets of
`[propext, Classical.choice, Quot.sound]` for all twenty
printed theorems (one with none); lake by elan path from the
main snapshot. Early run proof-script errors only (unused
section variable, deprecated `push_neg`, `Ne.symm` direction,
scalar-cancellation form, parity witness, `even_zero` name),
fixed with no statement weakening, that run's sorryAx not
claimed.

Entry 644 QUEUED behind 643, no posting/card attempted;
nothing upstream. Next entry 645.
Skip `nut-fullerene-odd-frustration-only-c42` as a fresh
attempt without the exact posed definitions or a new
uniqueness/counterexample method.
