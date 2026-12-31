# oeis-a230194.R1.H2 — subcases (entry 665, explicitly non-progress)

Stated step: for all naturals `n`, if
`5 < n` and `1005 < n`, then there exist
positive naturals `x y z` with
`x + y + z = n` such that `6*x-1`,
`6*x+1`, `6*x-5`, `6*x+5`, `6*y-1`,
`6*y-5`, `6*y+5`, `6*(x+y)+5`, `6*z-1`,
`6*z-5` and `6*z+5` are all prime.

Maths iteration 229 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) returned
`steps_paused` on two consecutive deals,
so dealing stopped for the iteration; no
leases taken or released, no working
lease or notes. This candidate was chosen
from stored scout metadata (deal24h-4,
othersWorking 0, points 22), ID matched
character-for-character, avoiding maths
iterations 1-228, the early 83 entries
and recorded dead ends.

Genuine attempt: outside Lean, a sieve
check found such a decomposition for
every `n` with `1005 < n <= 20005`, with
no counterexample. But the conclusion
requires prime constellations of the
forms `6x-5, 6x-1, 6x+1, 6x+5` and
`6y-5, 6y-1, 6y+5` in every large range,
a Dickson-type prime-constellation
assertion unavailable in Mathlib. No
general argument was found. Full step
untouched.

Result — explicitly non-progress subcases
(`OeisA230194H2Subcases.lean`): the
conclusion for `1005 < n < 3006`, in
eight chunks of 250 values of `n` by
`interval_cases`, each with an explicit
witness triple (largest witness component
2423) whose eleven prime values are
certified by `norm_num`; plus a witness
criterion and necessary conditions (any
such decomposition has `x, y, z >= 2`,
hence `n >= 6`).

Verification: Lean 4.33.1, exit 0 (47.0s
final, checker-output-229.txt), no
warnings; axioms `[propext]` criterion,
`[propext, Quot.sound]` necessary,
`[propext, Classical.choice, Quot.sound]`
chunk1/chunk8/finite_range/h2_subcase;
no sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 28.2s, exit 0.
An earlier generator script had a Python
syntax error only, fixed with no statement
change.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 5 child/batch titles (1 open
child #90525, titles only), no standalone
exact-title match; code-exact total 1
with no exact proof path; non-duplicate
at exact level. Variant crowded, 11
title matches (2 open), code-variant
total 1 with no variant path match.
Repos search 1 returned, no variant name
match. Titles/paths only. One child/batch
title carried a descriptive phrase, seen
only after the proof was written, not
read further or used. Handoffs/reviews/
proof/PR bodies not read or used; nothing
upstream, no fork/gh. Independently
written.

Entry 665 QUEUED behind 649-664 (head 648
posted), NOT posted.
