# oeis-a242442.R1.H2.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a242442.R1.H2.R1.H2
Entry 349, math iteration 161.

Stated step H2: for every even `n > 2000`
(and `n > 128`), there exist odd `u v` and an
integer `w ≥ -1` with `w % 6 = 5` such that
`24 * n + 4 = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases161.log; 64 scout releases
ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
mo-347914.R2.H2 (batch a; exponential sums
`sum A_i q_i^n` avoiding infinitely many prime
divisors, square-residue/Chebotarev ideas do
not close elementarily);
oeis-a399572.R2.H2 (batch b; cubic equation,
solutions form a recurrence/Pell-type family
with triangular values only in the listed set,
no elementary classification);
oeis-a064224.R1.H2 (batch c; pronic number
versus product of five or more consecutive
integers, no example searched, Diophantine-hard);
oeis-a087677.R1.H1.R1.H1.R1.H1 (batch f; floor
iteration reaching an integer for listed
residues mod 6561, hit times vary with higher
digits, no elementary closure);
oeis-a246907.R1.H2.R2.H1 (batch e; sigma
equation reduces to `(2A-1)(sigma(v)-v) = v-1`,
no elementary compositeness proof).
Other assessed not taken: definition-opaque
(sg, HasGDL, IsTerm, pentagonalMoment,
signedRepresentations, P1, IsStart, IsFactorialPrime,
bestSmoothBound, extremalNumber, OMA definitions,
etc.) and research/open (Wieferich primes,
Erdos52 sum-product, BSD, Newman partition
conjecture, Collatz, Hardy-Littlewood,
Cerny, sunflower, zeta values, etc.).

Chosen fallback: oeis-a242442.R1.H2.R1.H2,
explicit lease by identifier from scout
metadata (batch d deal 2, dealt lease
released), ID matched character-for-character,
lease prefix ac534baa, PLAN #3038160,
result #3038205, working lease released
ok=True.

Result explicitly non-progress: conclusion
for even `2000 < n ≤ 6000`, by a 2000-entry
witness table `(i, u, v, w)`, `n = 2002 + 2*i`,
eight chunks of 250, kernel-checked
validity+coverage (max `u = 213`, `v = 17`,
`w = 377`); criterion (natural `w` with
`w % 6 = 5` and `w ^ 2 = 24 * n - 23`, take
`u = v = 1`); necessary bounds
(`3 * u ^ 2`, `24 * v ^ 2`, `w ^ 2` each at most
`24 * n + 4` in `ℤ`).
Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (13s final,
checker-output-161.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, h2_subcase
[propext, Quot.sound]; criterion,
necessary_of_witness
[propext, Classical.choice, Quot.sound];
table1_check [propext]; table1_cov none.
Compile: first run proof-script errors only
(cast/mod and positivity forms), fixed, no
statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 349 queued behind 348 in Musemath).
