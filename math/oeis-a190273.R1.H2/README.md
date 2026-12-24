# oeis-a190273.R1.H2 — non-progress subcases (entry 383)

Stated step H2: for every prime `p > 300`
there are primes `p1 < p2` with
`p * p1 = p1 + p2 + 1`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases195.log; 60 scout releases ok=True (four
JSONDecodeError deals c4-c7, no lease), working
release ok=True, 61 total; oeis-a092938/a188542
not re-leased. Structural candidates
analysed/searched, released, no claim:
- oeis-a241568.R1.H2.R1.H1 (batch a) —
  Fibonacci non-residue mod p under congruence
  conditions; holds for all such primes
  p<200000 searched, no elementary proof.
- oeis-a082871.R1.H2 (batch g) — prime
  p in (x/2,x] not dividing 1+(x+1)..y;
  no all-divide example x<500 searched,
  no elementary closure.
- oeis-a227282.R1.H1 (batch h) — prime AP
  step primorial k; witnesses k=8,9,10 (a=199),
  none a<2000000 for k=11,12 searched,
  Dickson-type.
- oeis-a127441.R1.H2 (batch h) — prime gap
  (p-n)^2<=n; holds n<200000 searched,
  prime-gap hard.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A190273H2Subcases.lean`): conclusion for
prime `300 < p ≤ 2300`, by a 2000-entry
witness table `(p, p1)`, eight chunks of 250,
kernel-checked validity and coverage (entry
check vacuous for composite p via own
trial-division test, divisors 2..404,
soundness proved; max p1=71, max p2=93151);
criterion `2 * p - 3` prime (p1=2, 5<p);
necessary conditions `2 ≤ p1`, `p1 < p2`,
`p2 + 1 = (p - 1) * p1`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (1m7s
final, `checker-output-195.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed,
linter warnings in necessary_of_witness/
h2_subcase (unused h2 name, unused omega).
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion/h2_subcase,
[propext, Quot.sound] necessary_of_witness,
none table1_check/table1_cov.
Compile: early runs proof-script errors only
(isPrimeBool_of_prime bound, p2 bound,
multiplication identity forms), fixed, no
statement change; sorryAx in those runs
not claimed.
Machinery adapted from own entries
oeis-a047949.R1.H2 (entry 330) and
oeis-a157996.R1.H1.R1.H2 (entry 380), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
16e16ae1, PLAN #3057463, result #3057598,
working lease released ok=True. Entry 383
QUEUED behind 382, not posted. Usage ~69% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
