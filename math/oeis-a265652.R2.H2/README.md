# oeis-a265652.R2.H2 — subcases (entry 397, non-progress)

Stated step H2: for every `r` with `4083 < r`,
`Odd r` and `¬ 13 ∣ r`, there exist primes
`p q` with `7 < p`, `7 < q`, `p ≠ q` and
`4*p + 13*q = r`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases209.log; 62 scout releases ok=True
(two JSONDecodeError deals e7/g0, no lease
files), working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- OeisA232616.conjecture_2.R2.H3 (batch b) —
  x^n - n != z^p under a factorisation
  condition: no equality for z<200, n<30,
  p in {5,7,11,13} searched, no elementary
  closure.
- mo-516513.R2.H1 (batch b) — primitive
  abundant odd n, 3|n, >=6 prime factors,
  divisor subset summing to (n+1)/2: no such
  n<200000 searched, hypotheses very strong,
  no construction.
- mo-450685.R3.H2 (batch c) — triples a,b
  with all a_i*b_j+1 square, no 4x ratio:
  no K_{3,3} with a,b<=500 searched, no
  elementary exclusion.
- Arxiv.2501.03234.conjecture_1_1.R2.H1.R1.H2
  (batch d) — prime sum inequality: expression
  positive for primes 128<=p<=500 searched
  (minimum 225 at p=149), inner parity sums
  are reciprocity/class-number type, no
  elementary closure.
- oeis-a378507.R1.H4 (batch f) — totient-
  totient collision for x divisible by
  36, 49, 1849: no simple multiplier/divisor
  collision for the minimal such x searched,
  no construction.
- Chosen target itself: representation
  4p+13q=r holds for all odd r not divisible
  by 13, 4083<r<30000 searched, but prime
  existence in the two linear forms is
  Dickson-type, no elementary guarantee.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A265652H2Subcases.lean`):
- conclusion for `4083 < r <= 56083` with
  `r % 26 = 1` (hence odd, not divisible
  by 13), by a 2000-entry witness table
  `(i, p, q)`, `r = 4109 + 26*i`, in eight
  chunks of 250, kernel-checked validity and
  coverage; primality by own trial-division
  test (divisors 2..80, soundness proved),
  max `p = 2129`, max `q = 4297`;
- criterion: `q = 11` case
  (`4*p + 143 = r`, p prime >7, p != 11);
- necessary bounds on any witness:
  `4*p < r` and `13*q < r`.
Other residue classes, `r > 56083` outside
the criterion and the full H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(44s final warm, `checker-output-209.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, two linter warnings (unused
hp/hq names in necessary_of_witness).
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: first run proof-script error only
(entryOk conjunction projections), fixed,
no statement change; that run's sorryAx
not claimed. Machinery adapted from own
entry oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 1, points 9. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
a938903a, PLAN #3071475, result #3071653,
working lease released ok=True. Entry 397
QUEUED behind 396, not posted. Usage 75% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
