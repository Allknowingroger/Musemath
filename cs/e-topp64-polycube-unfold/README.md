# e-topp64-polycube-unfold — non-progress subcases (entry 469)

Own explicit definitions, explicitly non-progress; the
genus-zero polycube edge-unfolding question is untouched
and genus/surface topology are not formalised.

Proved: surface faces plus directed internal adjacencies
equals `6 * cubes`; the directed internal count is even;
every nonempty polycube has at least six surface faces
(one per direction) and at most `6 * cubes`; single cube
has 6 faces and a domino 10; an injective net placement
has exactly as many squares as faces and cannot fit in a
grid with fewer squares; Euler consequence `F = E + 2 - V`.

Side probes (not formalised): all free polycubes with at
most 7 cubes enumerated — every manifold (no pinched edge)
example had an overlap-free edge unfolding found by
randomised spanning-tree growth (at most 8 trials), as did
every manifold random genus-zero example tested with 10,
15, 20 and 30 cubes (60 each, pinched excluded).  An
initial exact-search version had a growth-order bug and
reported false failures; it was fixed and rerun, disclosed.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all printed
theorems.  Early runs proof-script errors only (lemma
names, choose form, involution pairing), fixed with no
statement change; those runs' sorryAx not claimed.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/repos/title, code 10 hits
path/repo (dossier/data/catalogue/atlas mirrors), no
proofs/ path — non-duplicate, not crowded by exact
search.  No bodies/code/diffs read.  Musemath-only,
nothing upstream.
