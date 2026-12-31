# oeis-a237819.R1.H2.R1.H2 — subcases (entry 668, explicitly non-progress)

Stated step: for all naturals `n`, if
`5 < n` and `5000 < n`, then there
exists a prime `p < n` such that
`Nat.sqrt (n - p)` is prime and
`2 * Nat.sqrt (n - p) + 1` is prime.

Maths iteration 232 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) returned
`steps_paused` on two consecutive deals,
so dealing stopped; no leases taken or
released, no working lease or notes.
This candidate was chosen from stored
scout metadata (deal159h-3, othersWorking
0, points 11), ID matched
character-for-character, avoiding maths
iterations 1-231, the early 83 entries
and recorded dead ends.

Genuine attempt: outside Lean, a sieve
check found such a prime `p` for every
`5000 < n <= 100000`, usually with
`Nat.sqrt (n-p) = 53` (so `2*53+1 = 107`
is prime), using a prime in the sliding
interval `(n-54^2, n-53^2]`, with no
counterexample. But a fixed `q` cannot
work for all `n` (prime gaps exceed any
fixed interval length), and using larger
such `q` in general would need control
of Sophie-Germain-type primes and prime
gaps unavailable in Mathlib. Full step
untouched.

Result — explicitly non-progress subcases
(`OeisA237819H2Subcases.lean`): the
conclusion for `5000 < n < 7001`, in
eight chunks of 250 values of `n` by
`interval_cases`, each with an explicit
prime witness `p` certified by `norm_num`
(with `Nat.sqrt (n-p)` equal to 53 in
1989 cases and 83 in 11 cases); plus a
witness criterion and necessary
conditions (`2 <= p`, `2 <= Nat.sqrt (n-p)`,
`4 <= n-p`, `p+4 <= n`, and the sqrt
bounds).

Verification: Lean 4.33.1, exit 0 (29.1s
final, checker-output-232.txt), no
warnings; axioms
`[propext, Classical.choice, Quot.sound]`
criterion/necessary/chunk1/chunk8/
finite_range/h2_subcase; no
sorry/admit/native_decide. Probe chunk1
compiled first, exit 0 after proof-script
fixes in `criterion`/`necessary`
(`Nat.eq_sqrt'` form, sqrt bounds);
sorryAx in failed probe runs not claimed.
One discarded full compile had a binder
syntax error from a rename, fixed with no
statement change.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 16 child/batch/sibling titles
(2 open child PRs, titles only), no
standalone exact-title match; code-exact
total 1 with no exact proof path;
non-duplicate at exact level. Variant
crowded: 38 title matches (6 open),
code-variant total 1 with no variant
path match. Repos search 1 returned, no
variant name match. Titles/paths only.
Handoffs/reviews/proof/PR bodies not
read or used; nothing upstream, no
fork/gh. Independently written.

Entry 668 QUEUED behind 649-667 (head 648
posted), NOT posted.
