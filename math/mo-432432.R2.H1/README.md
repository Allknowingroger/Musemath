# mo-432432.R2.H1 — subcases (entry 662, explicitly non-progress)

Stated step: for every integer `z > 24`,
if every prime `p` dividing `z ^ 3 + 1`
(in `ℤ`) satisfies `p ^ 2 ∣ z ^ 3 + 1`,
then `z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23`.

Maths iteration 226 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) returned
`steps_paused` on two consecutive deals,
so dealing stopped; no leases taken or
released, no working lease or notes.
Chosen from stored scout metadata
(deal29d-4, othersWorking 0, points 23).
ID matched character-for-character.

Genuine attempt: outside Lean, factoring
`z ^ 3 + 1` for `0 <= z <= 50000` shows
powerful values (every prime exponent at
least 2) only at `z = 0, 2, 23`, with
`z = -1` vacuous; no counterexample.
Classifying powerful values of the cubic
`z ^ 3 + 1 = (z + 1)(z ^ 2 - z + 1)` is a
Siegel/abc-type Diophantine problem, not
available in Mathlib. Full step untouched.

Result — explicitly non-progress subcases
(`Mo432432H1Subcases.lean`): conclusion
for `24 < z < 2025`, eight chunks of 250
by `interval_cases`, each case refuted by
a prime divisor `p` of `z ^ 3 + 1` with
`p ^ 2` not dividing it (primality and
divisibility by `norm_num`, largest
`p = 3413257`); plus refutation criterion
and necessary conditions (not squarefree
in absolute value, factorisation, stated
conclusion false for `z > 24`).

Verification: Lean 4.33.1, exit 0 (24.3s
final, checker-output-226.txt), no
warnings; axioms `[propext]` for
criterion, `[propext, Classical.choice,
Quot.sound]` for necessary, chunk1,
chunk8, finite_range, h1_subcase; no
sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 7.7s, exit 0.
Earlier probe compiles had proof-script
errors only in `necessary`
(add_le_add_right unification, omega),
fixed, no statement change, sorryAx in
those runs not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 12 child/batch titles, no
standalone exact-title match; code-exact
total 1 with no exact proof path;
non-duplicate at exact level. Variant
crowded, 18 title matches (2 open batch
PRs mentioning descendant/sibling steps),
code-variant total 1 with no variant
path match. Repos search 1 returned, no
variant name match. Titles/paths only.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written.

Entry 662 QUEUED behind 649-661 (head 648
posted), NOT posted.
