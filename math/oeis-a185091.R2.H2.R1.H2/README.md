# oeis-a185091.R2.H2.R1.H2 — non-progress subcases (entry 382)

Stated step H2: for every odd multiple of `3`
with `10151 < N` there are primes `p q` with
`N = p + 2 * q`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases194.log; 63 scout releases ok=True (one
JSONDecodeError deal a0, no lease), working
release ok=True, 64 total; oeis-a092938/a188542
not re-leased. Structural candidates
analysed/searched, released, no claim:
- OeisA1146.conjecture.R3.H2 (batch f) —
  k^4-1 | 2^k-1 implies a 2-power reduction;
  holds only for k=16,256 below 2000 searched
  (both powers of two), no elementary closure.
- mo-373497.R1.H3 (batch f) — m | totient(a*m+1),
  a < minFac m, composite with >=3 prime
  factors; no counterexample m<500 searched,
  no elementary closure.
- oeis-a099120.R2.H1 (batch d) — Kempner-type
  factorial divisibility; no counterexample
  m<60 searched, no elementary closure.
- wp-are-there-infinitely-many-prime-quadruplets.R1.H2
  (batch b) — Dickson-type, open.
- oeis-a248036.R1.H2 (batch h) — m+n |
  sigma(m)^2+sigma(n)^2; witnesses found
  n=901..920 searched, no construction.
- oeis-a006370.R1.H4 (batch d) — Collatz
  residue class n%32=31, no bounded descent.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A185091H2Subcases.lean`): conclusion for odd
multiples of 3, `10151 < N ≤ 22149`, by a
2000-entry witness table `(i, q)`,
`N = 10155 + 6 * i`, eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors 2..149,
soundness proved; max q=61);
criterion `N - 4` prime (q=2, 4≤N);
necessary conditions `2 ≤ p`, `2 ≤ q`,
`p < N`, `2 * q < N`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (1m39s
final, `checker-output-194.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: first full run exit 0 (an initial
invocation failed only because `lake` was not
on PATH, before any checking).
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 5. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
7d5244a3, PLAN #3057047, result #3057096,
working lease released ok=True. Entry 382
QUEUED behind 381, not posted. Usage ~69% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
