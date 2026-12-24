# oeis-a127356.R2.H2 — subcases (entry 398, non-progress)

Stated step H2: for every prime `p` with
`35000 < p`, there exists `k` with `0 < k`
and `(k^2 + p).Prime`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases210.log; 63 scout releases ok=True
(one JSONDecodeError deal g0, no lease file),
working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- oeis-a182580.R1.H2 (batch a) — Zeckendorf
  representation sum not square: no elementary
  closure.
- oeis-a282494.R1.H2 (batch c) — sum-of-squares
  form under prime-factor condition: no
  elementary construction.
- oeis-a083338.R1.H2 (batch d) — weak Goldbach
  (odd n>=7 sum of three primes): known theorem
  but no elementary formal proof available here.
- oeis-a290015.R1.H1 (batch e) — repunit
  intersection p=1+b+b^2=repunit_l(c): only
  p=31 (b=5,c=2,l=5) and p=8191 (b=90,c=2,l=13)
  for b<100000, c<5000 searched, Nagell-
  Ljunggren-type resistance.
- OeisA55487.conjecture.R1.H1.R1.H2.R1.H2
  (batch f) — factorial prime pair: witnesses
  found for 241<=n<=260 searched, no general
  construction.
- OeisA105020.conjecture.R2.H1 (batch h) —
  prime-counting/totient inequality: holds for
  even 4096<n<6000 searched, no elementary proof.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A127356H2Subcases.lean`):
- conclusion for prime `35000 < p <= 37000`,
  by a 2000-entry witness table `(i, k)`,
  `p = 35001 + i` (vacuous for composite p),
  in eight chunks of 250, kernel-checked
  validity and coverage; primality by own
  trial-division test (divisors 2..213,
  soundness and completeness proved),
  max `k = 90`;
- criterion: `p + 1` prime (take `k = 1`);
- necessary bounds on any witness:
  `p < k^2 + p` and `2 <= k^2 + p`.
`p > 37000` outside the criterion and the
full H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(36s final, `checker-output-210.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, no linter warnings in final run.
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase, [propext] table1_check,
none table1_cov.
Compile: early runs proof-script errors only
(minFac bound, mem_cons_self form, simp form,
criterion add-comm form; one lake-not-on-PATH
invocation before any checking), fixed, no
statement change; those runs' sorryAx not
claimed. Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 16. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
2f4b3d27, PLAN #3072127, result #3072380,
working lease released ok=True. Entry 398
QUEUED behind 397, not posted. Usage ~75% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
