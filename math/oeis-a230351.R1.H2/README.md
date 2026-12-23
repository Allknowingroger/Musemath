# oeis-a230351.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a230351.R1.H2
Entry 338, math iteration 150.

Stated step H2: for every `n` with `3 < n` and
`750 < n`, there exist `p q` with `0 < q`,
`p + q = n`, `p` prime, `2 * p ^ 2 - 1` prime
and `2 * q ^ 2 - 1` prime.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases150.log; 53 scout releases
ok=True, JSONDecodeError deals a6/e2/g4 with no
lease, too_many_leases deal b7 with no lease;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
EuclidNumbers.euclid_numbers_are_square_free.R2.H2
(batch a; Euclid squarefree step);
oeis-a036236.R1.H2 (batch b; infinitely many
`k` with `2 ^ k % k = n`, no example `k < 200000`
for `n = 3, 9, 11`, no construction);
oeis-a290203.R1.H2 (batch c; two primes covering
binomial coefficients, hypothesis fails only for
`m = 126, 210, 330, 630, 1144, 1360` below 2000,
no elementary closure);
oeis-a014197.R1.H1 (batch e; totient duplicate
for `1806 ^ 2 ∣ x`, candidate primes
`5, 13, 29, 173, 3613` with `q - 1` of the form
`2^a 3^b 7^c 43^d` work unless every one is
squared dividing `x`, no elementary closure);
oeis-a086550.R1.H2 (batch f; divisor-count
difference `d(k) - d(k - 1) = n`, no construction);
Erdos11.erdos_11.R1.H1 (batch g; odd `n` as
squarefree plus a power of two);
oeis-a227759.R1.H1 (batch h; almost-perfect
`sigma 1 k = 2 * k - 1` implies `k` a power of
two, odd case open).
Other assessed not taken: definition-opaque
(YoungDiagram maximizer, IsTerm, candidates, D,
IsLeyland, collatzStep, Immortal, terms, P,
OMA definitions, etc.) and research/open
(packing T-joins, Lovasz path removal, planar
odd cycles, kissing number, Goldfeld, Erdos
variants, Grothendieck constant, Shannon
capacity, Fermat-Catalan, Erdos-Szekeres,
Riemann hypothesis, ERH, etc.).

First fallback oeis-a213883.R1.H2 (batch a deal
2, held on its dealt lease, PLAN #3033665) was
released ok=True because its prime values are
hundreds of digits with no feasible kernel
primality certificate. Chosen fallback:
oeis-a230351.R1.H2, explicit lease by
identifier from scout metadata (batch d deal 0,
dealt lease released), ID matched
character-for-character, lease prefix cc5c0a27,
PLAN #3033673, result #3034078, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`750 < n ≤ 2750` by a 2000-entry certificate
table `(n, p, certP, certQ)` in eight chunks of
250, kernel-checked validity+coverage
(Pratt/Lucas certs for `2 * p ^ 2 - 1` and
`2 * (n - p) ^ 2 - 1`, leaves `≤ 20000` by own
trial division, soundness proved, own powmod,
Mathlib `lucas_primality`; `p` prime by same
trial division; witnesses `max p (n - p) ≤ 1827`);
criterion; necessary `2 ≤ p`, `2 ≤ q`, `p` odd
or `p = 2`, `p < n`, `q < n`. Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (60s final,
checker-output-150.txt in loop workspace; first
chunk probed first, exit 0), no
`sorry`/`admit`/`native_decide` (words in
comment only), four linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, h2_subcase
[propext, Classical.choice, Quot.sound];
criterion, necessary_of_witness
[propext, Quot.sound]; table1_check [propext];
table1_cov none.
Compile: first trial-division-only design
(divisors to 2600) out-of-memory killed on the
first chunk and a single large-prime `decide`
probe likewise; replaced by Pratt/Lucas
certificates. Then proof-script errors only
(`interval_cases` goal count), fixed, no
statement change. Machinery adapted from own
entry oeis-a228431.R1.H2 (entry 316), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 338 queued behind 337 in Musemath).
