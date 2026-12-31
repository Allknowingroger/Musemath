# oeis-a249902.R1.H2 — subcases (entry 656, explicitly non-progress)

Stated step H2: for every natural `k` with
`1000 < k`, `k % 30 = 12`, `k + 1` prime,
`2 * 3^k - 1` prime and `2 * 3^k + 1` prime,
`(3^(k+1) - 1) / 2` is not prime.

Maths iteration 220 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a returned
`steps_paused` on two consecutive deals, so
dealing stopped; no leases taken/released,
no working lease/notes. Chosen from stored
scout metadata (cancelled iteration 213 batch
a deal 0, othersWorking 0, points 22), ID
matched character-for-character.

Genuine attempt: outside Lean, every
`k = 30*t + 12` with `33 <= t <= 333`
(`k <= 10002`) was checked. In all but six
cases a prime factor at most `200000` of
`2 * 3^k - 1` or `2 * 3^k + 1`, or a factor
of `k + 1`, contradicts a hypothesis; in the
six remaining cases (`k = 2112, 2502, 3252,
4662, 4812, 9132`) Miller-Rabin tests found
both `2 * 3^k - 1` and `2 * 3^k + 1`
composite, so no `k <= 10002` satisfies all
hypotheses. No covering congruence or other
general argument was found. Full H2
untouched.

Result — explicitly non-progress subcases
(`OeisA249902H2Subcases.lean`): conclusion
for `1000 < k <= 2012`, `k % 30 = 12`, by
34 factor certificates (two chunks of 17,
`interval_cases`): each exhibits a prime
factor `q <= 147779` of `2 * 3^k - 1` or
`2 * 3^k + 1`, primality of `q` by
`norm_num`, divisibility by kernel `decide`
on exact numerals with `maxRecDepth` and
`exponentiation.threshold` raised and
disclosed, no `native_decide`; plus a
factor-obstruction criterion and the
necessary condition that if `(3^(k+1)-1)/2`
is prime then every divisor of `k + 1` is
`1` or `k + 1`.

Verification: Lean 4.33.1, exit 0, no
warnings; axioms `[propext, Classical.choice,
Quot.sound]` (factor_obstruction:
`[propext, Quot.sound]`); no
sorry/admit/native_decide (comment only).

Crowding: all-of-GitHub exact ID/title search
(PRs/issues/repos/code path, metadata only,
filtered programmatically, no bodies or
fragments): exact `oeis-a249902.R1.H2` no
standalone exact-title match (15 returned
titles are child/variant titles, all closed
except open variant PR #333430
`oeis-a249902.R2.H1.R1.H1.R1.H2.R1`, titles
only), no exact proof code path, so
non-duplicate at exact level; variant
crowded, 24 title matches (1 open), 24 code
paths including child reduction/proof paths
on upstream main and a dossier path in
oneski/left-to-solve-dossiers, paths only.
Repos search 0. Handoffs/reviews/proof/PR
bodies not read or used; nothing upstream,
no fork/gh. Independently written.

Entry 656 QUEUED behind 649-655 (head 648
posted), NOT posted.
