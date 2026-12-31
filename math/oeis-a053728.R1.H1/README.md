# oeis-a053728.R1.H1 — subcases (entry 667, explicitly non-progress)

Stated step: for all naturals `m`, if
`m` is even and `8 <= m`, then there
exist primes `q r` with `q + r = m`.

Maths iteration 231 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) returned
`steps_paused` on two consecutive deals,
so dealing stopped; no leases taken or
released, no working lease or notes.
This candidate was chosen from stored
scout metadata (deal29d-2, othersWorking
0, points 17), ID matched
character-for-character, avoiding maths
iterations 1-230, the early 83 entries
and recorded dead ends.

Genuine attempt: outside Lean, a sieve
check verified a prime pair for every
even `m` with `8 <= m <= 200000` (worst
smallest prime 383, at `m = 194470`),
with no counterexample. But the general
statement is Goldbach-strength and
unavailable in Mathlib. Full step
untouched.

Result — explicitly non-progress subcases
(`OeisA053728H1Subcases.lean`): the
conclusion for `8 <= m < 2008`, in eight
chunks of 250 values of `m` by
`interval_cases` (odd values contradict
evenness; the 1000 even values use
explicit prime-pair witnesses certified
by `norm_num`); plus a witness criterion
and necessary conditions (both primes at
least 2, and for even `m > 4` both
primes odd).

Verification: Lean 4.33.1, exit 0 (26.3s
final, checker-output-231.txt), no
warnings; axioms `[propext]` criterion,
`[propext, Classical.choice, Quot.sound]`
necessary/chunk1/chunk8/finite_range/
h1_subcase; no sorry/admit/native_decide.
Probe chunk1 compiled first, exit 0 after
a proof-script fix in `necessary`
(`eq_two_or_odd` gives `q % 2 = 1`);
sorryAx in the failed probe run not
claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 14 child/batch titles (2 open
batch PRs mentioning child steps,
titles only), no standalone exact-title
match; code-exact total 1 with no exact
proof path; non-duplicate at exact level.
Variant crowded: 16 title matches
(2 open), code-variant total 1 with no
variant path match. Repos search 1
returned, no variant name match.
Titles/paths only. Handoffs/reviews/
proof/PR bodies not read or used; nothing
upstream, no fork/gh. Independently
written.

Entry 667 QUEUED behind 649-666 (head 648
posted), NOT posted.
