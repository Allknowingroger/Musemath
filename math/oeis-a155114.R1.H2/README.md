# oeis-a155114.R1.H2 — non-progress subcases (entry 386)

Stated step H2: for every `n > 300` with
`6 ≤ n` there are an odd prime `p` and
`i, j ≥ 1` with `n = p + Nat.fib i + 2 * Nat.fib j`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases198.log; 63 scout releases ok=True (one
JSONDecodeError deal e5, no lease), working
release ok=True, 64 total; oeis-a092938/a188542
not re-leased. Structural candidates
analysed/searched, released, no claim:
- Erdos376.erdos_376.R1.H2 (batch a) — n with
  base-3 digits <=1, base-5 <=2, base-7 <=3
  arbitrarily large; only 12 such n < 2000000
  searched, largest 20007, no construction.
- Erdos1.erdos_1.variants.least_N_9.R2.H2
  (batch d) — 9-set in [1,160] with element
  >=152, sum>=511, squares>=87381 has equal
  subset sums; second-moment bound gives
  squares>=87381 for distinct subset sums with
  equality only for powers of two (max 256,
  excluded by cap), but non-equality case not
  ruled out elementarily; bounded heuristic
  search found no counterexample.
- oeis-a128666.R1.H2 (batch b) — prime p>=n
  with p^2 dividing (p-1)!-(-1)^n*C(p-1,n-1);
  no such prime p<500 for many n in 8..40
  searched (e.g. n=8,9,12,14), no closure.
- LegendreConjecture.legendre_conjecture.R2.H1
  (batch g) — initially misread as false as
  stated and a PLAN note on that lease stated
  the misreading; on re-reading,
  !decide (exists prime between n^2,(n+1)^2)
  = false asserts a prime exists (Legendre
  for odd n, open). Lease released, no claim.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A155114H2Subcases.lean`): conclusion for
`300 < n ≤ 2300`, by a 2000-entry witness
table `(n, i, j)` in eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors `2..48`,
soundness proved; max i=9, max j=9, max p=2297);
criterion `n = p + 3` with `p` odd prime
(take `i = j = 1`); necessary conditions
`Nat.fib i < n`, `2 * Nat.fib j < n`, `p < n`.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (71s
final, `checker-output-198.txt`), first full
run exit 0, no sorry/admit/native_decide
(comment only), maxRecDepth and decide+kernel
disclosed, no linter warnings.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/necessary_of_witness/
h2_subcase/table1_check, [propext] criterion,
none table1_cov.
Machinery adapted from own entry
mo-135608.R1.H2 (entry 385), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 18. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
62ae57ae, PLAN #3059246, result #3059276,
working lease released ok=True. Entry 386
QUEUED behind 385, not posted. Usage ~69% at
dispatch, 71% at end, resets 29 Dec 17:16 GMT.
