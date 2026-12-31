# oeis-a124867.R1.H2.R1.H2.R2.H1 — subcases (entry 660, explicitly non-progress)

Stated step: for every `m >= 583`, if `m`
is not prime, then there are primes
`p, q` with `p + q = 2 * m`.

Maths iteration 224 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a (cap 8) dealt
six steps before two consecutive
`steps_paused` errors stopped dealing.
Chosen deal a5, othersWorking 0, points 4,
kept on its dealt lease; other five leases
released verified ok=True, working lease
released verified ok=True after proof; no
notes. ID matched character-for-character.

Genuine attempt: conclusion is a Goldbach
partition of `2*m` with composite midpoint
`m`. Outside Lean, every composite
`583 <= m <= 100000` (89932 values) has
such a pair by sieve, worst prime distance
from midpoint 720 at m=68707, no
counterexample. General proof is
Goldbach-strength, not available in
Mathlib. Full step untouched.

Result — explicitly non-progress subcases
(`A124867H1Subcases.lean`): conclusion for
`583 <= m < 2583`, eight chunks of 250 by
`interval_cases` (270 prime `m` values by
`norm_num` contradiction, 1730 prime-pair
witnesses `p+q=2m`, max q=2687, primality
by `norm_num`); plus partition criterion
and necessary conditions (neither prime
is 2, both odd, midpoint between them).

Verification: Lean 4.33.1, exit 0 (19.6s
final, checker-output-224.txt), no
warnings; axioms standard
(`[propext, Classical.choice, Quot.sound]`
or subsets) for criterion, necessary,
chunk1, chunk8, finite_range, h1_subcase;
no sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 8.0s, exit 0.
Earlier probe compiles had proof-script
errors only in `necessary` (dvd direction,
Odd form), fixed, no statement change.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact ID title
search 0 matches, code-exact total 1 with
no exact proof path; non-duplicate at
exact level. Variant crowded, 23 title
matches (1 open, sibling
oeis-a124867.R1.H2.R1.H1 PR #248926,
title only), code-variant total 1 with no
variant path match. Repos search 1
returned, no variant name match. One
variant title (#392403) carried a
descriptive phrase, seen after the proof
was written, not read or used.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written.

Entry 660 QUEUED behind 649-659 (head 648
posted), NOT posted.
