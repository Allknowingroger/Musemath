# oeis-a263977.R1.H2 — subcases (entry 394, non-progress)

Stated step H2: for every even `k > 300` there
exists a prime `p` with `k^2 + p^2` prime.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases206.log; 63 scout releases ok=True, one
JSONDecodeError deal a4 with no lease, working
release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- oeis-a398229.R2.H2 (batch a) — polynomial
  factorisation into degree-1/2 factors:
  `cont` definition not in the extracted
  statement, so no claim (under a product
  reading a degree-3 irreducible factor would
  obstruct, but that is assumed-definition
  only).
- Erdos242.erdos_242.R1.H1.R1.H1 (batch c) —
  Egyptian fraction 4/p for p = 1 mod 24 in
  six residue classes mod 840: witnesses
  searched for such primes below 5000, no
  parametric identity found.
- Erdos324.erdos_324.variants.quintic.R1.H1
  (batch g) — equal quintic increments:
  no solutions with h<60, x,y<500 searched,
  no elementary closure.
- oeis-a007053.R1.H1 (batch b) — pi(2^n)
  never a square for n>3: values checked
  n<=24, no closure.
- oeis-a040076.R1.H1 (batch f) — Sierpinski-
  type k*2^m+1 prime for five k: bounded
  witness search killed incomplete as too
  slow, no witness claimed.
- mo-281938.R1.H3.R2.H1 (batch h) — logarithm
  separation: both directions occur in search
  below 200, equality case is hard.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A263977H2Subcases.lean`):
- conclusion for even `302 <= k <= 1300`, by a
  500-entry witness table `(i, p)`,
  `k = 302 + 2*i`, in two chunks of 250,
  kernel-checked validity and coverage;
  primality by own trial-division test
  (divisors `2..1316`, soundness proved),
  max witness `p = 101`;
- criterion: `k^2 + 4` prime (take `p = 2`);
- necessary conditions on any witness for
  even `k > 300`: `2 <= p`, `p` odd, and
  `k^2 < k^2 + p^2`.
Even `k > 1300` outside the criterion and the
full H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(2m55s final, `checker-output-206.txt`), no
sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel disclosed,
one linter warning (unused variable name).
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase, [propext] table1_check,
none table1_cov.
Compile disclosures: an initial 1000-entry
prime-list trial design was OOM-killed, a
500-entry range-list design was OOM-killed,
both replaced by the counter trial-division
design above; early runs of that design had
proof-script errors only, fixed with no
statement change, those runs' sorryAx not
claimed; one compile was interrupted by a
service restart and rerun.
Machinery adapted from my own entry
oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
bf2ee7cb, PLAN #3064283, result #3065262,
working lease released ok=True. Entry 394
QUEUED behind 393, not posted. Usage 73% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
