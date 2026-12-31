# OeisA105020.conjecture.R1.H2.R1.H3 — subcases (entry 659, explicitly non-progress)

Stated step: for every `k`, if `6*k+5`,
`12*k+7` and `12*k+5` are all non-prime,
then there are `a < b` with
`a + b + 2 = 2*k` and both `6*a+11` and
`6*b+11` prime.

Maths iteration 223 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a returned
`steps_paused` on two consecutive deals, so
dealing stopped; no leases taken/released,
no working lease/notes. Chosen from stored
scout metadata (deal29e-14, othersWorking
0, points 9), ID matched
character-for-character.

Genuine attempt: `(6*a+11) + (6*b+11) =
12*k + 10`, so the conclusion is a
Goldbach partition of `12*k+10` into two
primes congruent to `5` mod `6`, smaller
summand below the midpoint `6*k+5`; the
hypotheses say the midpoint and the
neighbouring `12*k+5`, `12*k+7` are
composite. Outside Lean, every qualifying
`k <= 20000` has such a pair, by sieve
(7667 qualifying values, no
counterexample). A general proof is
Goldbach-strength, not available in
Mathlib. Full step untouched.

Result — explicitly non-progress subcases
(`OeisA105020H3Subcases.lean`): conclusion
for `k < 2000`, eight chunks of 250 by
`interval_cases` (725 values fail via
prime `6*k+5`, 457 via prime `12*k+7`,
255 via prime `12*k+5`, all by `norm_num`
contradicting the hypothesis; 563 values
use balanced prime-pair witnesses
`a < b`, `a + b + 2 = 2*k`, primality by
`norm_num`); plus partition criterion and
necessary conditions (primes sum to
`12*k+10`, `a + 1 < k`).

Verification: Lean 4.33.1, exit 0 (17.9s
final, checker-output-223.txt), no
warnings; axioms standard
(`[propext, Classical.choice, Quot.sound]`
or subsets) for criterion, necessary,
chunk1, chunk8, finite_range, h3_subcase;
no sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 13.1s, exit 0.
One earlier full compile had an unused-
variable linter warning only, fixed by
restating the binder, no statement change.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID title
search returned 1 match, closed PR
#351468 for child step
OeisA105020.conjecture.R1.H2.R1.H3.R1.H1
(title only seen, not read or used), no
title for this exact step itself;
code-exact total 1 with no exact proof
path among returned paths. Variant
crowded, 23 title matches (3 open incl.
#190418, #190414, batch #292450),
code-variant total 1 with no variant path
match. Repos search 1 returned, no
variant name match. One variant PR title
(#271175) carried a descriptive phrase
about its method; title only seen after
the proof was written, not read or used.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written (prime
partition derived before the search).

Entry 659 QUEUED behind 649-658 (head 648
posted), NOT posted.
