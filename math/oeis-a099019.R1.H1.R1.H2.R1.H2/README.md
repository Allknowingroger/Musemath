# oeis-a099019.R1.H1.R1.H2.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a099019.R1.H1.R1.H2.R1.H2
Entry 348, math iteration 160.

Stated step H2: for every `k > 303` with
`k % 4 = 0`, there exist primes `p q` with
`p + q = k` or `p - q = k`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases160.log; 64 scout releases
ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
Erdos694.erdos_694.variants.carmichael.R1.H2
(batch a; totient existential, duplicate
preimages e.g. m=4p, k=3p give phi(2k)=phi(m),
no witness found);
Erdos939.erdos_939.R1.H1 (batch f; 4-full
a+b=c coprime, no example among generated
4-full numbers to 10^12, no construction);
Erdos1094.erdos_1094.R1.H1.R1.H1 (batch g;
binomial minFac bound, no elementary closure);
oeis-a233386.R1.H2.R1.H1 (batch h;
totient-product partition, no construction).
Other assessed not taken: definition-opaque
(cat, moment, a, stageEnd, schroderPoly, PC,
concatenation, partitionCount, ways, minSize,
w, row, OMA definitions, etc.) and
research/open (Furstenberg, Sidorenko,
Goldberg, Ramsey, Bass-Quillen, DeGiorgi,
Collatz, BSD, etc.).

Chosen fallback: oeis-a099019.R1.H1.R1.H2.R1.H2, explicit lease by
identifier from scout metadata (batch g deal 3,
dealt lease released), ID matched
character-for-character, lease prefix 0c6c582e,
PLAN #3037747, result #3037832, working lease
released ok=True.

Result explicitly non-progress: conclusion
(via sum) for `303 < k ≤ 8300`, `k % 4 = 0`,
by a 2000-entry witness table `(i, p)`,
`k = 304 + 4*i`, eight chunks of 250,
kernel-checked validity+coverage (own
trial-division primality, divisors `2..92`,
soundness proved, max `p = 139`); criterion
(`k - 3` prime, take `p = 3`); necessary
conditions (`2 ≤ p`, `2 ≤ q`, sum case
`p < k`, `q < k`).
Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (38s final,
checker-output-160.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), one linter warning (unused `h`),
raised `maxRecDepth` and
`decide +kernel` disclosed.
Axioms: finite_range, criterion, h2_subcase
[propext, Classical.choice, Quot.sound];
necessary_of_witness [propext, Quot.sound];
table1_check, table1_cov none.
Compile: first runs proof-script errors only
(trial-division bound, entry projections,
necessary omega), fixed, no statement change.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 4).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 348 queued behind 347 in Musemath).
