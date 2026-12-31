# oeis-a163511.R1.H4.R1.H2 — subcases (entry 664, explicitly non-progress)

Stated step: for all naturals `p m`, if
`p` is prime, `7 <= p`,
`p ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41,
43, 47, 53, 59, 67, 71, 73, 79, 83, 97,
113, 151]`, `m` is odd,
`1 < Nat.gcd (m ^ p) (2 ^ p - 1)`,
`Nat.gcd (m ^ p) (2 ^ p - 1) < 2 ^ p - 1`,
`Nat.gcd (m ^ p) (2 ^ p - 1) ∣ 3 ^ p - 1`
and `((m : ZMod (2 ^ p - 1)) ^ p + 1) ^ p
= 3 ^ p`, then `m ^ p` is not reachable
from `2 ^ (p - 1)` by steps
`a ↦ 2 * a + 1` or `a ↦ 2 ^ p * a`.

Maths iteration 228 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Desk batch a (cap 8) dealt three
steps, then returned `steps_paused` on two
consecutive deals, so dealing stopped.
This candidate (deal a1, othersWorking 0,
points 3) was kept on its dealt lease;
the other two leases were released
verified `ok=True`, and the working lease
was released verified `ok=True` after the
proof; no notes. ID matched
character-for-character.
Disclosure: while checking whether a
different dealt candidate's custom
definition was present, an extractor
printed a few lines of that candidate's
bundled private-theorem proof text; it
was not read further, not used, and that
candidate was rejected.

Genuine attempt: outside Lean, every
allowed prime `p < 200` and every odd
`m < 10000` (120000 pairs) was checked
against all hypotheses (gcd and `ZMod`
condition computed modularly): no pair
satisfies them. For allowed primes
`p < 500` whose Mersenne number has a
prime factor `q < 2000000`, multiples
`m = q * t` with odd `t < 2000` were also
checked: again no pair satisfies all
hypotheses. But in general the hypotheses
mix the prime divisors of `2 ^ p - 1` and
`3 ^ p - 1` with a `ZMod (2 ^ p - 1)`
equation and a binary-reachability
conclusion; no general argument was
found. Full step untouched.

Result — explicitly non-progress subcases
(`OeisA163511H2Subcases.lean`): the
conclusion for every `m` when `p` is one
of the Mersenne-prime exponents `13, 17,
31, 61, 89, 107, 127, 521, 607, 1279`
(all allowed), in three chunks, because
then `2 ^ p - 1` is prime (certified by
Mathlib's Lucas-Lehmer `norm_num`
extension), so the gcd is `1` or
`2 ^ p - 1`, contradicting the gcd
hypotheses; plus that criterion in
general, necessary conditions (`1 < m`
and a prime `q ∣ m` with `q ∣ 2 ^ p - 1`
and `q ∣ 3 ^ p - 1`), and the
reachability bound `2 ^ (p - 1) <= a`
for reachable `a`.

Verification: Lean 4.33.1, exit 0 (5.6s
final, checker-output-228.txt), no
warnings; axioms `[propext,
Classical.choice, Quot.sound]` for
criterion, necessary, reachable_le,
chunk1, chunk3, finite_range, h2_subcase;
no sorry/admit/native_decide. Probe slice
(chunk1) compiled first, 5.6s, exit 0.
Earlier probes: a discarded
`norm_num [mersenne]` primality design
hung over two minutes and was killed,
and literal `norm_num` primality of
`2147483647` hit kernel deep recursion;
both redesigned to the Lucas-Lehmer
extension. Other probe errors were
proof-script only (omega on the gcd
cases, `Relation.ReflTransGen` name,
unused-variable warnings), fixed, no
statement change, sorryAx in those runs
not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact-ID search
returned 2 child titles (both closed,
#377154 and #405644, titles only), no
standalone exact-title match; code-exact
total 1 with no exact proof path;
non-duplicate at exact level. Variant
crowded, 17 title matches (3 open),
code-variant total 1 with no variant
path match. Repos search 1 returned, no
variant name match. Titles/paths only.
Handoffs/reviews/proof/PR bodies not
read or used, apart from the disclosed
extractor exposure above; nothing
upstream, no fork/gh. Independently
written.

Entry 664 QUEUED behind 649-663 (head 648
posted), NOT posted.
