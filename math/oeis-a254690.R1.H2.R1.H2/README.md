# oeis-a254690.R1.H2.R1.H2 — subcases (entry 395, non-progress)

Stated step H2: for every `n` with `450 < n`
and `7 <= n`, there exist primes `p1 < p2`
with `p1 + p2 = 2*n` and a prime `r` with
`r + 6` prime and `r < p2 - p1 < r + 6`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases207.log; 61 scout releases ok=True
(three JSONDecodeError deals f3-f5, no lease
files), working release ok=True, 62 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Erdos398.erdos_398.R2.H1 (batch b) — Wilson
  prime quotient ((p-1)!+1)/p^2 not a square:
  checked non-square for known Wilson primes
  13 and 563, no elementary exclusion in
  general (Wilson primes unknown beyond).
- OeisA76495.conjecture.R1.H1.R1.H2.R1.H3
  (batch b) — sigma(n) != k*n+5, n odd
  nonsquare with >=54 prime factors: abundancy
  product over first 54 odd primes is about
  5.002, so size alone does not close it.
- Erdos197.erdos_197.R1.H2 (batch b) —
  partition of N into two index-ordered
  3-term-AP-free sequences: no elementary
  explicit construction found.
- Erdos373 maximal-solution variant (batch h)
  and oeis-a235112.R1.H1 nth-prime bound
  (batch h) — no elementary closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A254690H2Subcases.lean`):
- conclusion for `450 < n <= 2450`, by a
  2000-entry witness table `(n, p1, r)` in
  eight chunks of 250, kernel-checked validity
  and coverage; primality by own
  trial-division test (divisors `2..80`,
  soundness proved), max `p1 = 1163`,
  max `r = 4871`;
- criterion: restated witness;
- necessary conditions on any witness for
  `450 < n`: `p1 < n < p2`, `p2 - p1` even,
  `6 <= p2 - p1`.
`n > 2450` outside the criterion and the full
H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(1m23s final, `checker-output-207.txt`), no
sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, one linter warning (unused hn7).
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h2_subcase,
[propext] criterion, none
table1_check/table1_cov.
Compile: early runs proof-script/table-format
errors only (entryOk projection nesting,
table theorem names, prime-dvd argument order,
parity bounds), fixed, no statement change;
those runs' sorryAx not claimed.
Machinery adapted from my own entry
oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 5. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
144696fb, PLAN #3065622, result #3066015,
working lease released ok=True. Entry 395
QUEUED behind 394, not posted. Usage ~73% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
