# oeis-a157996.R1.H1.R1.H2 — non-progress subcases (entry 380)

Stated step H2: for every prime `q > 400` there
are primes `p₁ p₂` with `p₁ + 2 < p₂` and
`q = 1 + p₁ + p₂`.

Genuine attempt (bounded, honest): eight sequential
scout batches a-h, statement-lines only, lease IDs
saved immediately to `leases192.log`; 62 scout
releases ok=True (two JSONDecodeError deals g4/g5,
no lease), working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- Erdos445.erdos_445.R1.H2 (batch a) — inverse in
  shifted interval, `(a-r)^(2k), (b-r)^(2k) < p^(k+1)`,
  `a*b = 1 [MOD p]`; holds for all primes p<200 at
  k=1,2 in search, fails small p at k=3, Thue-type
  resistance, no elementary closure.
- mo-368866.R2.H1 (batch d) — `x^2 + y^3 = z!`,
  `3 ∤ x`, `y % 3 = 2` implies `z ≤ 21`; only
  solution z=4, (x,y)=(4,2) for z≤15 searched,
  modular constraints do not close elementarily.
- oeis-a239884.R1.H2 (batch b) — square
  `primeCounting (primeCounting (k*n))`, `k ≤ n`;
  witnesses for all 70<n≤2070 in search (max k=710),
  primeCounting certificates infeasible at scale.
- oeis-a210642.R1.H2.R1.H2 (batch h) — prime
  n<p<2n separating factorials mod p; witnesses for
  odd composite n≤801 searched, no construction.
- mo-29233.R1.H1 (batch f) — polynomial coefficient
  sign, n≤7000; finite but certificate-infeasible.
- Erdos770.erdos_770.parts.ii.R1.H2 (batch f) —
  prime with i^n=1 mod p for i≤M; analytic.
- oeis-a187808.R1.H3 (batch c), oeis-a231557.R1.H2
  (batch f) — prime witness existence, finite-range
  only.
- Rest definition-opaque or research/open
  (singular cardinals, weighing matrices, sphere
  packing, weak BSD, Frankl, log-rank, odd perfect
  numbers, etc.).
- Two bounded searches timed out / were killed
  incomplete and replaced by leaner bounded
  searches, disclosed.

Result — explicitly non-progress
(`A157996H2Subcases.lean`): conclusion for prime
`400 < q ≤ 2400` by a 2000-entry witness table
`(q, p₁)`, eight chunks of 250, kernel-checked
validity and coverage (entry check vacuous for
composite q via own trial-division test, divisors
2..49, soundness proved, and a proved lemma that
primes pass the test; max p₁=47);
criterion `q - 4` prime (p₁=3, 9<q);
necessary conditions `2 ≤ p₁`, `p₁ + 6 ≤ q`,
`p₂ < q`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (16s
final, `checker-output-192.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: early proof-script errors only
(conjunction projections, simp form, a=1 case in
trial-list lemma, List.mem_cons_self form), fixed,
no statement change; sorryAx in those runs
not claimed.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 7. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
f87624a4, PLAN #3055823, result #3055899,
working lease released ok=True. Entry 380
QUEUED behind 379, not posted. Usage ~68% at
dispatch, 69% end, resets 29 Dec 17:16 GMT.
