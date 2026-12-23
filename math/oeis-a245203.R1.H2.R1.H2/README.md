# oeis-a245203.R1.H2.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a245203.R1.H2.R1.H2
Entry 342, math iteration 154.

Stated step H2: for every `n` with `1150 < n`,
there exists `k ≤ n` with `4 * (n - k) + 3`
and `4 * (n + k) + 3` both prime.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases154.log; 62 scout releases
ok=True, two JSONDecodeError deals b1/e5 with
no lease, working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a307792.R1.H2 (batch b; digit product of
triangular number for `n = 2^i 3^u 5^(v+1) 7^w`
— only `n = 5` up to `10^7`, no elementary
proof);
oeis-a291855.R1.H2 (batch d; Mersenne
exponent `n % 3 = 2`, `n % 8 = 3 or 5` — first
case `n = 107`, value `2^n + 2^54 + 1`
composite with factor 843589, no elementary
closure);
mse-2615963.R2.H2.R1.H2 (batch g;
Giuga/Carmichael type — hypotheses force `n`
squarefree, no example below 200000, no
elementary closure);
BealConjecture.beal_conjecture.R1.H1.R1.H2.R1.H2
(batch g; modular residues satisfying the
equation with conclusion failing are possible
mod 11, 19 and 29 separately, no modular
closure).
Other assessed not taken: definition-opaque
(genity/nthPrime, trib, a/b, y, IsLatin/
Orthogonal, partitionNumber, rareDistances,
state/nextRow, IsTwinPrime, partialProduct,
heightLE/rank, C, a, digitSum, a, subseqSums,
IsSpherePacking/upperDensity, rieszPowNorm/
gammaRatio, isCompletionArray/additivePeriod,
StrongProbablePrime, structureAt/neighbors,
OMA definitions, etc.) and research/open
(Erdos345/213/385/1052/930/101/1174/456/699/78,
Maxwell, MOLS order 10, Dubner twin Goldbach,
elliptic rank, sphere packing, discrete log,
factoring in P, ERH, Vizing, switching
reconstruction, etc.).

Chosen fallback: oeis-a245203.R1.H2.R1.H2, explicit lease by
identifier from scout metadata (batch c deal 6,
dealt lease released), ID matched
character-for-character, lease prefix a8ddc8f9,
PLAN #3035432, result #3035530, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`1150 < n ≤ 3150`, by a 2000-entry witness
table `(n, k)`, eight chunks of 250,
kernel-checked validity+coverage (primality by
own trial-division test, divisors `2..114`,
soundness proved, max `k = 135`); criterion
(`4 * n + 3` prime, take `k = 0`); necessary
conditions (both primes `3` mod `4`, sum
`8 * n + 6`). Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (2m11s final,
checker-output-154.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), two linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, h2_subcase
[propext, Classical.choice, Quot.sound];
criterion, necessary_of_witness
[propext, Quot.sound]; table1_check,
table1_cov none.
Compiled first run, no statement change.
Trial-division machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 7).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 342 queued behind 341 in Musemath).
