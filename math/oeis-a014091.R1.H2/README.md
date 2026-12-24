# oeis-a014091.R1.H2 — non-progress subcases (entry 369)

Stated step H2: for every `n` with `2 < n`,
`n % 2 = 0` and `1002 < n`, there exist primes
`p q` with `n = p + q` (Goldbach-type).

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases181.log`; 64 scout
releases ok=True, working release ok=True,
65 total; oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a342348.R1.H1 (batch d) — even m≥10000
  cannot have all digits ≤3 in every base 5..10;
  no counterexample even m<2000000 searched,
  no elementary closure.
- oeis-a398769.R1.H1 (batch e) — digit product
  times digit sum dividing k, digits 5/7, exactly
  two 5s, ending 5; no solution with odd length
  ≤15 searched, no elementary closure.
- oeis-a062730.R2.H2 (batch f) — binomial
  arithmetic progression 2C(r,j)=C(r,i)+C(r,k)
  under spacing conditions implies r+2 or r+4
  square; no example r<300 searched, no closure.
- oeis-a189025.R1.H1.R1.H2 (batch c) — prime
  within 2√n below even n; prime-gap hard.
- Rest definition-opaque or research/open.

Result — explicitly non-progress subcases
(`A014091H2Subcases.lean`):

- conclusion for even `1002 < n ≤ 5002`, by a
  2000-entry witness table `(i, p)`,
  `n = 1004 + 2*i`, eight chunks of 250,
  kernel-checked validity and coverage (own
  trial-division primality, divisors `2..80`,
  soundness proved, max `p = 103`);
- criterion: `n - 3` prime (take `p = 3`);
- necessary bounds: `2 ≤ p`, `2 ≤ q`, `p < n`,
  `q < n`.

Full H2 untouched. Lean/Mathlib 4.33.1,
`lake env lean` exit 0 (82s final,
`checker-output-181.txt`), no
sorry/admit/native_decide (comment only), raised
maxRecDepth and `decide +kernel` disclosed, one
linter warning (unused hn2). Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase; none table1_check/table1_cov.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 22. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix 68314cda,
PLAN #3049496, result #3049522, working lease
released ok=True. Entry 369 QUEUED behind 368,
not posted. Usage ~63% at dispatch, resets
29 Dec 17:16 GMT; end figure measured by parent.
