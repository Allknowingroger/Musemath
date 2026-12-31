# Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.H2 — subcases (entry 666, explicitly non-progress)

Stated step: with `v q j = z.1 * z.2`,
where `z` is the `j`-fold iterate of
`(x, y) -> (y, (q-2)*y + q - x)` starting
from `(1, 2*q-1)`, for all naturals
`q j J`, if `5 <= q`, `2 <= j`, `j < J`
and `10^18 < v q j`, then
`v q j != v 4 J`.

Maths iteration 230 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) dealt eight
steps; this candidate (deal a3,
othersWorking 0, points 7) was kept on
its dealt lease, ID matched
character-for-character, the other seven
leases released verified `ok=True` and
the working lease released verified
`ok=True` after the proof; no notes.
Avoiding maths iterations 1-229, the
early 83 entries and recorded dead ends.

Genuine attempt: outside Lean, `v q j`
was computed for `5 <= q <= 500`,
`2 <= j < 40`: of the 17868 pairs with
`v q j > 10^18`, none equals `v 4 J` for
`J` near `(v q j)^(1/4)` (the only
possible size, since `v 4 J` is quartic
in `J`), and no counterexample was
found. But in general `J` can be as
large as about `(v q j)^(1/4)`, far
larger than `j`, so equality is an
exponential-versus-quartic Diophantine
assertion; no general argument was
found and none is available in Mathlib.
Full step untouched.

Result — explicitly non-progress subcases
(`CrystalsComponentsUniqueH2Subcases.lean`):
the conclusion for all `q j` satisfying
the hypotheses whenever additionally
`J <= 22359`, by size alone: the `q = 4`
iterate has the closed form
`v 4 J = (2*J^2+4*J+1)*(2*J^2+8*J+7)`,
which is at most `10^18` exactly up to
`J = 22359` (sharp: `v 4 22360 > 10^18`),
while `10^18 < v q j` by hypothesis.
Plus the closed-form criterion and the
necessary condition that any equality
with `10^18 < v q j` forces `J >= 22360`.

Verification: Lean 4.33.1, exit 0 (5.1s
final, checker-output-230.txt), no
warnings; axioms `[propext, Quot.sound]`
pair4/criterion, `[propext,
Classical.choice, Quot.sound]`
v4_le/v4_22360_gt/necessary/h2_subcase;
no sorry/admit/native_decide. Probe slice
(closed form and bound) compiled first,
exit 0 after a Prod.ext proof-script fix;
an earlier final compile had only a
push_neg deprecation warning, removed
with no statement change; sorryAx in the
failed probe run not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 1 child title (closed #378411,
title only), no standalone exact-title
match; code-exact total 1 with no exact
proof path; non-duplicate at exact level.
Variant crowded: the dotted variant
in:title search returned 0 (tokenisation),
so a supplementary "1601.03081" in:title
search was run, returning 127 titles
(11 open among the 100 returned),
including sibling/ancestor steps;
code-variant total 1 with no variant path
match. Repos search 1 returned, no variant
name match. Titles/paths only. One open
variant title in another repository
carried a descriptive method phrase, seen
only after the proof was written, not
read further or used. Handoffs/reviews/
proof/PR bodies not read or used; nothing
upstream, no fork/gh. Independently
written.

Entry 666 QUEUED behind 649-665 (head 648
posted), NOT posted.
