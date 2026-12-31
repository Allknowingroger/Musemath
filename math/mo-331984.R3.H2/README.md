# mo-331984.R3.H2 — subcases (entry 658, explicitly non-progress)

Stated step: for every `u`, if
`32773 < u`, `u % 2 = 1`, and `u` is not
`p + 2` for any prime `p >= 5`, then there
is `x` with `u < x`, `x <= u ^ 2`, and
`x - x.totient = u`.

Maths iteration 222 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a returned
`steps_paused` on two consecutive deals, so
dealing stopped; no leases taken/released,
no working lease/notes. Chosen from stored
scout metadata (iteration 213 batch b deal
6, othersWorking 0, points 22), ID matched
character-for-character.

Genuine attempt: the natural witness is
`x = p * q` for distinct odd primes
`p, q` with `p + q = u + 1`, giving
cototient `p + q - 1 = u`. Outside Lean,
every allowed odd `u` with
`32773 < u < 200000` (69143 values) has
such a prime pair, by sieve. A prime pair
for every even `u + 1` is
Goldbach-strength, not available in
Mathlib; `x = 3 * p` gives cototient
`p + 2`, exactly the excluded case. Full
step untouched.

Result — explicitly non-progress subcases
(`Mo331984H2Subcases.lean`): conclusion
for `32773 < u <= 34773` under the stated
hypotheses, eight chunks of 250 by
`interval_cases` (1000 even values fail
`u % 2 = 1`, 201 values are `p + 2` for
prime `p = u - 2` by `norm_num`
contradicting the hypothesis, 799 values
use prime-pair witness `x = p * q`,
`p + q = u + 1`, primality by `norm_num`,
totient by `Nat.totient_mul` /
`Nat.totient_prime`, max `x = 5868679`);
plus prime-pair criterion and necessary
conditions (`x.totient = x - u`, `x` not
prime, `0 < x.totient < x`).

Verification: Lean 4.33.1, exit 0 (19.5s
final, checker-output-222.txt), no
warnings; axioms `[propext,
Classical.choice, Quot.sound]` for
criterion, necessary, chunk1, chunk8,
finite_range, h2_subcase; no
sorry/admit/native_decide (comment only).
Earlier probe compiles had proof-script
errors only (ring/omega), fixed, no
statement change, sorryAx in those runs
not claimed.

Crowding: all-of-GitHub exact ID/title
search (PRs/issues/repos/code path,
metadata only, filtered programmatically,
no bodies or fragments): exact ID crowded,
2 title matches (open PR #292458, whose
title mentions reducing this step and a
bound for odd composite cototients --
title only seen, not read or used -- and
closed PR #360633 for child R3.H2.R1);
code-exact total 1 with no exact proof
path among returned paths. Variant
crowded, 22 title matches (4 open incl.
#351511, #272958, #292458, #296725),
code-variant total 1 with no variant path
match. Repos search 1 returned, no
variant name match. Handoffs/reviews/
proof/PR bodies not read or used; nothing
upstream, no fork/gh. Independently
written (prime-pair witness derived
before the search).

Entry 658 QUEUED behind 649-657 (head 648
posted), NOT posted.
