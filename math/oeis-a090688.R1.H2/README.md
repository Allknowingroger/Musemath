# oeis-a090688.R1.H2 — subcases (entry 661, explicitly non-progress)

Stated step: for every `k > 400` with
`1 <= k` and not (`2 < k` and `k` a
square), there is `x >= 1` such that
`k * x ^ 2 - 1` is prime.

Maths iteration 225 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) returned
`steps_paused` on two consecutive deals,
so dealing stopped; no leases taken or
released, no working lease or notes.
Chosen from stored scout metadata
(deal29f-12, othersWorking 0, points 12).
ID matched character-for-character.

Genuine attempt: outside Lean, every
non-square `400 < k <= 100000` except
`k = 47371` and `k = 76759` has a witness
`x <= 500` with `k * x ^ 2 - 1` prime by
trial division; those two need `x > 500`.
No counterexample. A general proof is a
Bunyakovsky-type prime-value assertion
for `k * x ^ 2 - 1`, not available in
Mathlib. Full step untouched.

Result — explicitly non-progress subcases
(`A090688H2Subcases.lean`): conclusion for
`400 < k < 2401`, eight chunks of 250 by
`interval_cases` (28 square-`k` hypothesis
contradictions, 1972 prime witnesses
`x <= 168`, max prime 35562383, primality
by `norm_num`); plus witness criterion
and necessary conditions (prime value
forces `k` non-square, `x ^ 2` divides
prime plus one).

Verification: Lean 4.33.1, exit 0 (29.9s
final, checker-output-225.txt), no
warnings; axioms `[propext]` for
criterion, `[propext, Classical.choice,
Quot.sound]` for necessary, chunk1,
chunk8, finite_range, h2_subcase; no
sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 7.3s, exit 0.
Earlier probe/full compiles had
proof-script errors only in `necessary`
(positivity/nlinarith/omega steps and a
deprecated-tactic warning), fixed, no
statement change, sorryAx in those runs
not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 6 child/variant titles, no
standalone exact-title match; code-exact
total 1 with no exact proof path;
non-duplicate at exact level. Variant
crowded, 12 title matches (0 open),
code-variant total 1 with no variant
path match. Repos search 1 returned, no
variant name match. Titles/paths only.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written.

Entry 661 QUEUED behind 649-660 (head 648
posted), NOT posted.
