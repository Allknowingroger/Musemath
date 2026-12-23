# oeis-a214891.R1.H2.R3.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a214891.R1.H2.R3.H2
Entry 340, math iteration 152.

Stated step H2: for every `m` with `10000 < m`,
`m % 4 = 0`, `m % 16 ≠ 0` and `m` not in
`{23, 44, 71, 79, 184, 519, 599, 4024}`,
there exist naturals `a b c d` with
`m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases152.log; 63 scout/working
releases ok=True, JSONDecodeError deals b2, f1
with no lease; oeis-a092938/a188542 not
re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a068869.R1.H1 (batch c; even `n ≥ 6`,
`n ! + n ^ 2` not square — no square for even
`n < 402`, valuation/modular arguments do not
close);
oeis-a340462.R1.H2.R1.H2 (batch d; hypothesis
solutions at `t = 19, 342` for `t ≤ 5000`, no
counterexample, Pell-type, no elementary
closure);
oeis-a357678.R1.H2.R1.H2 (batch b;
`10 ^ (2 ^ k) + 1` composite for `k > 20` —
small prime factors found only for some `k`
in `21..40` by divisor search
`p ≡ 1 [MOD 2 ^ (k + 1)]`);
oeis-a325639.R1.H3 (batch e; sigma-xor
equation, no example for odd abundant
nonsquare `n ≤ 200000`).
Other assessed not taken: definition-opaque
(GP/IsCap/MixedFree, IsSternPrime, IsEPerfect,
primeTypeCount, pairSeq, liouville, a, cell,
dist2, catalogue/append3, binaryGoldbach,
budget/candidate, partitionCount, OMA
definitions, etc.) and research/open (Erdos
107/1052/647/912/479/386/724, graceful trees,
Tuza, regular primes, zeta zeros, BSD,
Seymour self-minor, etc.).

Chosen fallback: oeis-a214891.R1.H2.R3.H2,
explicit lease by identifier from scout
metadata (batch a deal 1, dealt lease
released), ID matched character-for-character,
lease prefix c1d29432, PLAN #3034665, result
#3034696, working lease released ok=True.

Result explicitly non-progress: conclusion for
`10000 < m ≤ 18000` with `m % 4 = 0` and
`m % 16 ≠ 0`, by a 2000-entry witness table
`(i, a, b, c, d)` for `m = 10004 + 4 * i`,
eight chunks of 250, kernel-checked
validity+coverage (the one index with
`m % 16 = 0` in range, `m = 11264`, is a dummy
entry excluded by hypothesis); criterion
`m = a ^ 2 + b ^ 2`; necessary bounds
`a ^ 2 ≤ m`, `b ^ 2 ≤ m`, `c ^ 4 ≤ m`,
`d ^ 4 ≤ m`. Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (17s final,
checker-output-152.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, necessary_of_witness
[propext, Quot.sound]; criterion_sq [propext];
h2_subcase [propext, Classical.choice,
Quot.sound]; table1_check [propext];
table1_cov none.
Compile: first run proof-script error only
(`simp` made no progress), fixed, no statement
change. Witness-table machinery adapted from
own entry oeis-a273568.R1.H2.R1.H2 (entry 339),
disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 7).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 340 queued behind 339 in Musemath).
