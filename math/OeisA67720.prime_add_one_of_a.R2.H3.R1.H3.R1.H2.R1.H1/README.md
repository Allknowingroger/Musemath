# OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H2.R1.H1 — FULL proof (entry 653)

Stated step H1: for all naturals `k p` with
`300 < k <= 600`, `3 <= k`, `k` odd,
`totient (k^2+1) = k * totient (k+1)`, `k+1`
not prime, at least 3 prime factors of `k+1`,
at least 4 prime factors of `k^2+1`, `p` prime,
`p % 4 = 1`, `p^2 ∣ k^2+1`, `p ∣ totient (k+1)`,
`p ∣ (k - totient (k+1))^2 + 1`, a prime
`q ∣ k+1` with `p ∣ q-1`, a prime factor `s`
of `k^2+1` with `s % 4 = 1` and factorization
exponent 1, the squarefree-kernel quotient
dividing `totient (k+1)`, `64 ∣ totient (k+1)`,
and `k+1 <= (k+1 - totient (k+1))^2`, conclude
`False`.

Maths iteration 217 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a dealt 8 step
problems (cap 8); the other seven were
definition-opaque, analytic or research/open
(oeis-a224418 polynomial step, Erdos500 Turan
step, oeis-a118201 sequence step, Erdos680
prime-gap step, OeisA247824 von Mangoldt step,
OeisA245211 definition-opaque, oeis-a266003
descent step) and their scout leases were
released ok=True. This step was kept on its
dealt lease (othersWorking 0, points 1), ID
matched character-for-character; working lease
released ok=True after verification.

Result — FULL proof of H1 as stated
(`OeisA67720H1Full.lean`, `h1_full`): the
totient equation alone never holds for odd
`k` in `301..600` (150 values; closest at
`k = 555`, 153120 vs 153180; left side smaller
for 58 values, larger for 92, so no size or
2-adic argument separates them in general),
hence all other hypotheses are redundant on
this finite branch. Each totient value is
certified from the prime factorization of
`k^2+1` and of `k+1` via `Nat.totient_mul`,
`Nat.totient_prime_pow`, `Nat.totient_prime`
(primality/coprimality by `norm_num`), 300
lemmas, dispatched by `interval_cases`.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(18s, `checker-output-217.txt`), no
sorry/admit/native_decide (comment only), no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
totient_ne/h1_full and sampled totient lemmas.
Earlier compiles were proof-script errors only
(trailing `norm_num` after `rw` closed goals;
prime-power cases needing it), fixed with no
statement change; no sorryAx run claimed.

Crowding (all-of-GitHub search 2026-12-30,
exact ID/title across PRs/issues/repos/code
path, metadata only, filtered programmatically,
no bodies/fragments read): exact ID
OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H2.R1.H1
— 0 exact-title matches and no exact code path
(code-exact total 0), non-duplicate at exact
level. Variant OeisA67720 is crowded: 13 title
matches in lefttosolve2/open-math-agents,
including open PRs #116043 (R2.H1), #375325
(batch R2.H3.R1) and #375186 (batch
R2.H3.R1.H1.R1.H1 + 3 more) and closed
sibling/reduction PRs, titles only seen, not
used; code-path metadata (26 paths) shows
ancestor/sibling proof and reduction paths on
upstream main, paths only. Repository search
for the variant returned 0 matches.
Handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork/gh).
Entry 653 QUEUED behind 649-652 (head 648
posted), not posted. Usage 81% at dispatch
(resets 5 Jan 18:18 GMT, stop >=88%); end
figure to be measured by parent.
