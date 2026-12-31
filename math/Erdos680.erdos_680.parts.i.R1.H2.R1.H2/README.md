# Erdos680.erdos_680.parts.i.R1.H2.R1.H2 — subcases (entry 657, explicitly non-progress)

Stated step: eventually in `n`, if
`n % 30 = 13` or `n % 30 = 23` and
`n + 4`, `n + 6`, `n + 8` are all
non-prime, then there is `k != 0` with
`(n + k).minFac > k ^ 2 + 1`.

Maths iteration 221 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a returned
`steps_paused` on two consecutive deals, so
dealing stopped; no leases taken/released,
no working lease/notes. Chosen from stored
scout metadata (iteration 217 batch a deal
3, othersWorking 0, points 16), ID matched
character-for-character.

Genuine attempt: outside Lean, every
qualifying `n` with `1000 < n <= 1000000`
(32880 values) was checked by sieve: each
has a prime `p = n + k` with `k <= 114` and
`k ^ 2 + 1 < p` (worst `k = 114` at
`n = 492113`, largest `k / sqrt n` about
0.77). In general this needs a prime, or an
integer all of whose prime factors are
large, within about `sqrt n` above `n`:
prime gaps of order `sqrt n`, not available
in Mathlib and open in this strength. Full
step untouched.

Result — explicitly non-progress subcases
(`Erdos680H2Subcases.lean`): conclusion for
`28000 < n <= 30000` under the stated
hypotheses, eight chunks of 250 consecutive
values by `interval_cases` (1866 fail the
congruence, 78 have one of `n + 4`, `n + 6`,
`n + 8` prime by `norm_num`, 56 qualifying
cases exhibit a prime witness `n + k`,
`k <= 34`, primality by `norm_num`,
`minFac` rewritten by
`Nat.Prime.minFac_eq`); plus a prime-witness
criterion and necessary conditions on any
witness (`k ^ 2 + 1 < n + k`, every prime
divisor of `n + k` exceeds `k ^ 2 + 1`, and
if `n + k` is composite then
`(k ^ 2 + 1) ^ 2 < n + k`).

Verification: Lean 4.33.1, exit 0, no
warnings; axioms `[propext, Classical.choice,
Quot.sound]` for criterion, necessary,
chunk1, chunk8, finite_range, h2_subcase;
no sorry/admit/native_decide (comment only).

Crowding: all-of-GitHub exact ID/title search
(PRs/issues/repos/code path, metadata only,
filtered programmatically, no bodies or
fragments): exact `Erdos680.erdos_680.parts.i.R1.H2.R1.H2` 0 title matches,
code-exact total 1 with no exact proof path
among returned paths, so non-duplicate at
exact level; variant crowded, 7 title
matches (3 open, incl. parent
`...R1.H2.R1` PR #190500 and sibling PR
#212720, titles only), code-variant total 1
with no variant path match. Repos search 1
returned, no variant name match.
Handoffs/reviews/proof/PR bodies not read or
used; nothing upstream, no fork/gh.
Independently written.

Entry 657 QUEUED behind 649-656 (head 648
posted), NOT posted.
