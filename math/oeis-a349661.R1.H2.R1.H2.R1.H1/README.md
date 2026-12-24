# oeis-a349661.R1.H2.R1.H2.R1.H1 — non-progress subcases (entry 368)

Stated step H1: for every `n > 1000000000` with
`n % 4 ≠ 0`, either `n = x^4 + y^2 + 2*r*(r+1) + 1`
or `n = x^4 + y^2 + 2*r^2 + 2*4^k`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases180.log`; 61 scout
releases ok=True, three JSONDecodeError deals with
no lease (b3, g2, g3), working release ok=True,
62 total; oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- Erdos931.erdos_931.variants.exists_prime.R1.H2.R2.H1
  (batch a) — consecutive primes p<q, triple inside
  (p,q) all prime factors ≤ q-p-3; smooth-number
  (Stormer-type) resistance, no elementary proof.
- arxiv-1809.08324.R2.H2 (batch b) — bipartite
  density cycle length ≤ k under kα+β>1; no
  formalisable elementary closure found.
- oeis-a191363.R1.H1.R2.H1.R1.H2 (batch d) — sigma
  equation (p+1)σ(m)+2=2pm; p=(σ(m)+2)/(2m-σ(m))
  determined, no solution for odd composite
  m<200000 searched (only 3^e gives p=3, excluded
  by coprimality/σ parity), no elementary closure.
- oeis-a302174.R1.H2.R1.H4 (batch e) —
  u^k+2t^2=v^k, k odd ≥7, coprime u,v;
  Catalan-type, no elementary closure.
- mse-4756846.R1.H2.R1.H2 (batch f) — Fibonacci
  prime quotients for 13 listed primes; witnesses
  for some (e.g. p=29 n=24, p=89 n=8) with
  135–441 digit quotients, none found n<80 for
  p=41,53,67,73,107,113, certificates infeasible.
- oeis-a343973.R1.H2 (batch g) — 3·2^j-1 prime
  implies 3·2^(j+1)-1 composite (j≥7); Sophie-type
  (2p+1), no elementary proof.
- Rest definition-opaque or research/open.

Result — explicitly non-progress subcases
(`A349661H1Subcases.lean`):

- conclusion via the first disjunct for
  `1000000000 < n ≤ 1000002000`, `n % 4 ≠ 0`, by a
  2000-entry witness table `(i, x, y, r)`,
  `n = 1000000001 + i`, eight chunks of 250,
  kernel-checked validity and coverage (dummy
  entries where `n % 4 = 0`), max `x = 65`,
  `y = 31622`, `r = 22360`;
- criterion: `n = y^2 + 1` gives the conclusion;
- necessary bounds on any first-disjunct witness:
  `x^4 ≤ n`, `y^2 ≤ n`, `2*r*(r+1) < n`.

Full H1 untouched. Lean/Mathlib 4.33.1,
`lake env lean` exit 0 (11s final,
`checker-output-180.txt`), no
sorry/admit/native_decide (comment only), raised
maxRecDepth and `decide +kernel` disclosed, no
linter warnings. Axioms exactly
[propext, Quot.sound] finite_range/
necessary_of_witness/h1_subcase; [propext]
criterion/table1_check; none table1_cov.
Compile disclosures: early runs proof-script
errors only (finite_range maxRecDepth/heartbeat
timeouts from table unfolding, fixed by a generic
conclusion_of_mem lemma, no statement change;
those runs' sorryAx not claimed).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 5. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix d172e20f,
PLAN #3048946, result #3049083, working lease
released ok=True. Entry 368 QUEUED behind 367,
not posted. Usage 63% at dispatch, resets
29 Dec 17:16 GMT; end figure measured by parent.
