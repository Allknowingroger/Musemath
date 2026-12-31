# oeis-a361914.R1.H1 — subcases (entry 663, explicitly non-progress)

Stated step: for all naturals `p b c l`,
if `p` is prime, `2 <= b`, `2 <= c`,
`l` is prime, `5 <= l`,
`p = 1 + b + b ^ 2` and
`p = ∑ i ∈ Finset.range l, c ^ i`,
then `p = 31 ∨ p = 8191`.

Maths iteration 227 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) dealt five
steps, then returned `steps_paused` on two
consecutive deals, so dealing stopped.
This candidate (deal a2, othersWorking 0,
points 14) was kept on its dealt lease;
the other four leases were released
verified `ok=True`, and the working lease
was released verified `ok=True` after the
proof; no notes. ID matched
character-for-character.

Genuine attempt: outside Lean, every
`b <= 10 ^ 6` with `1 + b + b ^ 2` prime
(88117 values) was checked for a repunit
representation with prime length at least
5, and every repunit with `c <= 200000`
and prime length at least 5 was checked
for the form `1 + b + b ^ 2`; only
`(p, b, c, l) = (31, 5, 2, 5)` and
`(8191, 90, 2, 13)` occur, no
counterexample. But this is a
Nagell-Ljunggren-type exponential
Diophantine equation, not available in
Mathlib. Full step untouched.

Result — explicitly non-progress subcases
(`OeisA361914H1Subcases.lean`): conclusion
for `b < 202`, four chunks of 50 by
`interval_cases` (composite
`1 + b + b ^ 2` refuted by a factor
certificate; prime values refuted via
`c ^ 4 <= p`, `2 ^ (l - 1) <= p` and
`l ∣ p - 1`, the order of `c` modulo `p`,
leaving finitely many `(c, l)` pairs
checked by `norm_num`; `b = 5` and
`b = 90` give the two conclusions);
plus a factor criterion, necessary
conditions (`c ^ 4 <= p`,
`2 ^ (l - 1) <= p`, `c < p`, `31 <= p`,
`l ∣ p - 1`), and infinite congruence
families `b % 7 ∈ {2, 4}` (`3 <= b`),
`b % 13 ∈ {3, 9}` (`4 <= b`),
`b % 19 ∈ {7, 11}` (`5 <= b`), where
`7`, `13`, `19` respectively divide
`1 + b + b ^ 2`.

Verification: Lean 4.33.1, exit 0 (20.5s
final, checker-output-227.txt), no
warnings; axioms `[propext]` for
criterion, `[propext, Classical.choice,
Quot.sound]` for necessary, family_seven,
chunk1, chunk4, finite_range, h1_subcase;
no sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 10.2s, exit 0.
Earlier probe compiles had proof-script
errors only (mod arithmetic in the
families, `range_subset` vs
`range_subset_range`, deprecated
`push_neg`, unused-variable warnings),
fixed, no statement change, sorryAx in
those runs not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 4 child titles (2 open,
#378664 and #409948, titles only), no
standalone exact-title match; code-exact
total 1 with no exact proof path;
non-duplicate at exact level. Variant
crowded, 7 title matches (2 open),
code-variant total 1 with no variant
path match. Repos search 1 returned, no
variant name match. Titles/paths only.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written.

Entry 663 QUEUED behind 649-662 (head 648
posted), NOT posted.
