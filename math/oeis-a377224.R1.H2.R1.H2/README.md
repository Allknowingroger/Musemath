# oeis-a377224.R1.H2.R1.H2 — subcases (entry 396, non-progress)

Stated step H2: for every `n != 1` with
`n % 3 = 1` and `3000 < n`, there exist
integers `k y z` with
`25*k^2 + y^2 + z^2 = 20*n + 2`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases208.log; 61 scout releases ok=True
(three JSONDecodeError deals a3/e5/e7, no
lease files), working release ok=True, 62
total; oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1.H1
  (batch a) — odd multiple of 3, 2m-1 not
  squarefree, shift m-2^j with no squared
  prime factor >=5: holds for all such
  m<20000 searched, no elementary closure.
- mo-478169.R1.H2 (batch c) — multiplicative
  f with f(1+u)=1+f(u), commutator identity:
  reduced to f(c)=f(z)^2-f(z)f(x)-f(y)f(z)
  for z=x+y, c=xy-yx; divisibility-additivity
  steps all reduce to f(x+y)=f(x)+f(y), no
  elementary closure found.
- mse-4887134.R2.H2 (batch d) — Wieferich-type
  for 3*2^k+1 not squarefree; and
  oeis-a297844.R1.H1.R1.H1.R1.H1 (batch g) —
  sigma5(cofactor) not a fifth power: mod-11
  fifth-power check eliminates many cases
  (sigma5 mod 11 = product of (a_q+1) over
  prime factors with Legendre symbol 1, or 0),
  but combined mod 11/31/41/61/71 checks
  still leave cases (e.g. cofactor 102, 222
  below 2000), no full closure.
- Erdos839.erdos_839.parts.i.R1.H2 (batch e)
  convex differences superlinear, and
  wp-agrawal-s-conjecture.R3.H2.R1.H2 (batch e)
  inverse residue sums: no elementary closure.
- Chosen target itself: representation by
  25k^2+y^2+z^2 holds for all n%3=1,
  3000<n<20000 searched, but sum-of-two-squares
  choice of k has no elementary guarantee.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A377224H2Subcases.lean`):
- conclusion for `3000 < n <= 8998` with
  `n % 3 = 1`, by a 2000-entry witness table
  `(i, k, y, z)`, `n = 3001 + 3*i`, in eight
  chunks of 250, kernel-checked validity and
  coverage; max `k = 19`, `y = 294`, `z = 421`;
- criterion: restated witness;
- necessary bounds on any witness:
  `25*k^2 <= 20*n+2`, `y^2 <= 20*n+2`,
  `z^2 <= 20*n+2`.
`n > 8998` outside the criterion and the full
H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(19s final, `checker-output-208.txt`), no
sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, no linter warnings.
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/h2_subcase,
[propext] criterion/table1_check, none
table1_cov.
Compile: first run proof-script error only
(interval_cases upper bound in chunk
location), fixed with by_cases chunk split,
no statement change; that run's sorryAx not
claimed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 7. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
34cc6853, PLAN #3066695, result #3066779,
working lease released ok=True. Entry 396
QUEUED behind 395, not posted. Usage 75% at
start and end, resets 29 Dec 17:16 GMT.
