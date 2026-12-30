# benzenoid-convexity-deficit-unimodal — non-progress subcases (entry 642)

Left to Solve chemistry iteration 52 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): do benzenoids thin out
steadily on both sides of the most common degree of
non-convexity? The posed notion of convexity deficit, the
benzenoid class counted, and whether the count is fixed, free
or one-sided are unpinned here. This is a File entry whose
checker is not ready, so it cannot be settled on the desk; a
verified Lean subcase is not a settlement, and "proof
accepted · statement being verified" elsewhere is not settled
chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-51 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 3 returned, 0 exact; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5
hits, path/repo only, none with the exact ID in
path/repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. No bodies,
code, diffs, or handoffs were read or used, no rate limit
hit.

Deep search (`benzenoid52_search.py`,
`benzenoid52b_search.py`): fixed polyhexes enumerated by
translation-normalised growth for `h = 1..11` (counts 1, 3,
11, 44, 186, 814, 3652, 16689, 77359, 362671, 1716033).
Two deficit shadows, both unimodal with contiguous support
at every `h ≤ 11`: perimeter deficit `(p - pmin) / 2`
(mode at deficit 6, 6, 7, 9, 9 for `h = 7..11`; at `h = 11`
the distribution is 24, 249, 1164, 3876, 12264, 34263,
78990, 165144, 295356, 438264, 434784, 251655) and
directional gap count, the cells missing from the three
directional line hulls (mode at gap 1, 2, 2, 3, 3 for
`h = 7..11`; at `h = 11` the distribution is 34056,
121542, 270687, 390912, 372963, 260154, 147138, 69690,
30741, 11910, 4269, 1392, 435, 108, 30, 6). No
non-unimodal distribution and no general unimodality proof
found; the posed deficit notion is not extracted.

Proved Lean subcases, explicitly non-progress
(`BenzenoidDeficitSubcases.lean`): unimodality basics
(constant and antitone sequences, shift shadow, mode
maximality from both sides); log-concavity shadow (geometric
sequences are log-concave, and a fall at a positive term of
a log-concave sequence persists to the next step);
perimeter/adjacency arithmetic (`p + 2e = 6h` forces `p`
even, `p ≤ 6h`, and `p ≤ 4h + 2` for a connected shadow);
deficit integrality, deficit zero iff minimal perimeter,
deficit monotonicity; gap-fill counting; benzenoid vertex
shadow parity and bound; enumerated distribution totals
and unimodal chains for `h = 7, 8, 9, 11`; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem52.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms subsets of
`[propext, Classical.choice, Quot.sound]` for all
twenty-five printed theorems (one with none); lake by elan
path from the main snapshot. Early run proof-script errors
only (shift index form, multiplication lemma form,
deprecated `push_neg`), fixed with no statement weakening,
that run's sorryAx not claimed.

Entry 642 QUEUED behind 641, no posting/card attempted;
nothing upstream. Next entry 643.
Skip `benzenoid-convexity-deficit-unimodal` as a fresh
attempt without the exact posed deficit definition or a new
unimodality/counterexample method.
