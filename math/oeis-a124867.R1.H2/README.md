# oeis-a124867.R1.H2 — non-progress subcases (entry 384)

Stated step H2: for every `n > 1017` there are
primes `p < q < r` with `p + q + r = n`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases196.log; 63 scout releases ok=True (one
JSONDecodeError deal f7, no lease), working
release ok=True, 64 total; oeis-a092938/a188542
not re-leased. Structural candidates
analysed/searched, released, no claim:
- mse-5150281.R1.H2 (batch a) — support set
  with sum of p-th powers zero, p>7 prime,
  2p+1 composite; no signed distinct-absolute
  example of size 13 with values <=25 for
  p=13 by meet-in-the-middle search, and no
  elementary construction found.
- mo-481127.R2.H2 (batch b) — 5-adic
  polynomial in u,v,z; symbolic factorisation
  gives no factor, bounded search found
  negative values, no elementary closure.
- oeis-a300869.R1.H2 (batch d) — equal
  repunits in distinct prime bases imply
  composite; no equality with bases <200 and
  lengths <=29 searched, Nagell-Ljunggren
  type resistance.
- Erdos677.erdos_677.R2.H2.R1.H1 (batch g) —
  five-consecutive-product ratio with
  2/3-part coefficients; no equality for
  n<5000, m<n+50 searched, no Diophantine
  closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A124867H2Subcases.lean`): conclusion for
`1017 < n ≤ 3017`, by a 2000-entry witness
table `(n, p, q)` in eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors `2..55`,
soundness proved; max q=109, max r=3011);
criteria even `n` with `n-5` prime (p=2,q=3)
and odd `n` with `n-8` prime (p=3,q=5);
necessary conditions `2 ≤ p`, `p < q`,
`q < r`, `r < n`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (28s
final, `checker-output-196.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed,
linter warnings (unused hr, unused h17).
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion_even/
criterion_odd/h2_subcase, [propext, Quot.sound]
necessary_of_witness, none
table1_check/table1_cov.
Compile: early runs proof-script errors only
(obtain destructing the primality test,
left-nested conjunction projections), fixed,
no statement change; sorryAx in those runs
not claimed.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 17. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
eced3deb, PLAN #3058044, result #3058320,
working lease released ok=True. Entry 384
QUEUED behind 383, not posted. Usage ~69% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
