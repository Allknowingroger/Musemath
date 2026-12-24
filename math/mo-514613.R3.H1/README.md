# mo-514613.R3.H1 — FULL proof (math, Lean)

Problem page: https://lefttosolve.com/p/mo-514613.R3.H1
Entry 360, math iteration 172.

Stated step H1: for every `n : ℕ` with
`4 ≤ n ≤ 100`, the determinant over
`ZMod 65521` of the matrix with entries
`1` if `|i - j|` is prime and `0` otherwise
(indices `i j : Fin n`) is nonzero.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases172.log; 64 scout releases
ok=True; oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a262700.R1.H2.R2.H1 (batch a;
prime-counting with divisibility ceilRoot —
hypothesis `ceilRoot 4 (pi (y^4)) ≤ sqrt (pi (y^4))`
held only for y = 4, 11 among y ≤ 47 searched,
quotients 24 and 875, no elementary closure);
oeis-a008839.R1.H2 (batch b; decimal digit 0
in `5^k` for listed residues mod 1024 — no
counterexample k ≤ 20000 searched);
oeis-a329254.R1.H2 (batch b; palindrome in
base 10 and base n — witnesses found for
n = 1001..1010 searched, no construction);
oeis-a185351.R1.H1 (batch c; odd perfect
n % 12 = 1) and oeis-a324713.R1.H2.R1.H1
(batch d; `p * s^2` perfect, p % 4 = 1 — Euler
form, no elementary exclusion);
oeis-a088060.R1.H2 (batch c; Fibonacci square
finiteness), oeis-a064114.R1.H2.R1.H1
(batch d; unitary abundant/pseudoperfect),
OeisA63880.unique_primitive_108.R1.H2.R1.H3
(batch e; powerful d, sigma/usigma equation),
oeis-a000330.R3.H1.R3.H2 (batch e; three
generalised polygonal pyramidal numbers);
mo-273976.R1.H2.R1.H1 (batch g; equal prime
orders of 2 mod q, r — no example with
q, r < 5000 searched; one Mersenne-factor
search was killed incomplete and replaced by
the bounded prime search, disclosed);
oeis-a390117.R1.H1 (batch g; prime `2 * k * n + 1`
with `k^2 ≤ n`).
Other assessed not taken: definition-opaque
(OMA definitions, Candidate, Survives,
Uncovered/Good, IsLexEarliest, stage,
linkedCount, Coding, etc.) and research/open
(weak BSD, Artin primitive roots, Navier-Stokes,
Mandelbrot local connectivity, Frankl-type,
Erdos variants, etc.).

Chosen target: mo-514613.R3.H1, explicit lease
by identifier from scout metadata (batch f
deal 7, dealt lease released), ID matched
character-for-character, lease prefix
c1a99e62, PLAN #3043641, result #3044559,
working lease released ok=True.

Result FULL H1, genuine progress: for each
n = 4..100 a certificate inverse matrix over
ZMod 65521, each row encoded as one Nat in
base 8388608 (digits are the entries, each
< 65521). The kernel checker (digit extraction
in chunks of 8) verifies every encoded entry
is < 65521 and that each row of A * B, computed
as a sum of encoded rows of B (no carries, since
at most 100 entries each < 65521 sum to
< 8388608), reduces digitwise mod 65521 to the
corresponding unit row. A proved soundness
lemma gives A * B = 1, hence det A ≠ 0.
Determinants computed externally were all
nonzero mod 65521 for n = 4..100, consistent.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (8m43s final,
checker-output-172.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`,
`maxHeartbeats 0` and `decide +kernel`
disclosed. Axioms: h1 [propext, Classical.choice, Quot.sound];
two unnecessary-simpa linter warnings.
Compile disclosures: an Array-based checker
prototype was OOM-killed and a first
unchunked-list checker compile was killed
incomplete (too slow); both replaced by the
base-8388608 encoded-row checker with
chunked digit extraction. Bridge proof-script
errors only in early compiles, fixed, no
statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 23).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 360 queued behind 359 in Musemath).
