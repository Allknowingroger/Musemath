# OeisA238568.conjecture_3.R2.H2 — subcases (entry 654, explicitly non-progress)

Stated step H2: for every natural `n > 100`,
there exists `j` with `1 <= j`,
`j < Nat.primeCounting (n^2)`, and
`n^2 + j - 1` prime.

Maths iteration 218 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a dealt 8 step
problems (cap 8); this step was kept on its
dealt lease (othersWorking 0, points 12), ID
matched character-for-character, the other
seven scout leases were released ok=True
(oeis-a122276 analytic limit, oeis-a030173
definition-opaque, Erdos325 weaker counting
step, Erdos828 totient-divisibility
infinitude, Erdos241 asymptotic step, Erdos82
graph step, OeisA69922 prime-gap step), and
the working lease was released ok=True after
verification.

Genuine attempt: outside Lean, the least
prime at or above `n^2` was checked for every
`101 <= n <= 5000` with no failure; the margin
`(pi(n^2)-2) - (p-n^2)` is smallest at
`n = 101` (1240). But a general proof needs a
prime-gap bound of size about
`pi(n^2) ~ n^2/(2 log n)`: Bertrand only gives
a prime below `2*n^2`, and Nagura-type bounds
(prime between `x` and `6*x/5`, width `n^2/5`)
are already too weak at `n = 101`
(`pi(10201) = 1252 < 10201/5`) and relatively
worse thereafter. No Mathlib prime-gap bound
strong enough was found, so the full H2 is
untouched.

Result — explicitly non-progress subcases
(`OeisA238568H2Subcases.lean`): conclusion for
`100 < n <= 2100` by 2000 norm_num-certified
prime witnesses `p = n^2+j-1` (max `j = 109`,
max `p = 4410019`), eight chunks of 250 by
`interval_cases`, using `110 <= pi(n^2)` from
the first 110 primes (largest 601, finset
certificate) and monotonicity of
`Nat.primeCounting`; a criterion reformulating
the conclusion as a prime `p` with `n^2 <= p`
and `p + 1 < n^2 + pi(n^2)`; necessary
conditions on any witness (`j != 1`,
`j % 2 = n % 2`, prime strictly between `n^2`
and `n^2 + pi(n^2) - 1`).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(3m50s final, `checker-output-218.txt`), no
sorry/admit/native_decide (words in comment
only), no linter warnings in final run;
`maxRecDepth` raised for the 110-prime finset
certificate, disclosed. Axioms exactly
[propext, Classical.choice, Quot.sound] for
pi_ge_110/pi_ge_of_gt/finite_range/h2_subcase/
criterion/necessary_of_witness/chunk1 and
sampled prime lemmas. An earlier compile had
proof-script errors only (unknown `le_or_lt`,
unused-variable warning), fixed with no
statement change; that run's sorryAx was not
claimed.

Crowding (all-of-GitHub search 2026-12-30,
exact ID/title across PRs/issues/repos/code
path, metadata only, filtered programmatically,
no bodies/fragments read): exact ID
OeisA238568.conjecture_3.R2.H2 — no standalone
exact-title match and no exact code path
(code-exact total 0), non-duplicate at exact
level; the exact ID string appears as a prefix
of a child step in open batch PR #367645
(title truncated there, child suffix not
confirmed), titles only seen, not used.
Variant OeisA238568 is crowded: 54 title
matches in lefttosolve2/open-math-agents
(17 open, including sibling R2.H1 in open
batch #331445), and code-path metadata shows
45 paths including sibling proof
proofs/OeisA238568.conjecture_3.R2.H1.lean and
reduction reductions/OeisA238568.conjecture_3.R2.lean
on upstream main, paths only. Repository
search for the variant returned 0 matches.
Handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork/gh).
Entry 654 QUEUED behind 649-653 (head 648
posted), not posted. Usage 82% at dispatch
(resets 5 Jan 18:18 GMT, stop >=88%); end
figure to be measured by parent.
