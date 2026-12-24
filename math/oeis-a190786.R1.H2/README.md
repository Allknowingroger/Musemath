# oeis-a190786.R1.H2 — non-progress subcases (entry 391)

Stated step H2: for every `m` with `0 < m`,
`Odd m`, every prime exponent in the
factorisation of `2*m-1` even, and
`2*m-1` not a prime power,
`sigma 1 (2*m-1) ≠ 3*m`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases203.log; 62 scout releases ok=True
(two JSONDecodeError deals f3/f4, no lease),
working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Chosen target itself (batch a): the
  factorisation hypothesis makes 2m-1 a
  square s^2, and sigma(s^2)=3(s^2+1)/2 has
  no solution for odd s<5000 with at least
  two prime factors searched, but the ratio
  sigma(s^2)/s^2 crosses 3/2 (below at s=35,
  above at s=15), so no elementary size or
  modular closure.
- oeis-a046232.R1.H1 (batch a) — k%4=1 with
  base-4 palindrome k^3 implies k=4^n+1;
  only k=5,17,65,257,1025,4097,16385,65537
  for k<200000 searched, no elementary
  digit argument found.
- oeis-a090531.R1.H1 (batch d) — squarefree
  d not dividing 8! has a multiple m with
  m-1,m+1 prime; witnesses for all such
  d<500 searched (m<=171468), but the
  general statement needs Dirichlet-type
  input, no elementary construction.
- oeis-a097587.R1.H2 (batch b) — prime
  primorial(p_n)+m with m<8p_n for n>50;
  primorial certificates infeasible at this
  scale, no elementary closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A190786H2Subcases.lean`): conclusion for
odd `m ≤ 1999` (factorisation and
prime-power hypotheses not needed), by a
1000-entry factorisation-certificate table
in four chunks of 250, kernel-checked
validity and coverage (own trial-division
primality, divisors `2..64`, soundness
proved; `sigma 1 (2*m-1)` from the certified
factorisation by a proved multiplicativity
lemma); criterion: conclusion whenever
`2*m-1 = p^e`, `p` prime, `e ≥ 1`;
necessary condition: equality with `m` odd
forces `1999 < m` and `2*m-1` not a prime
power. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(16s final, `checker-output-203.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion_prime_pow/
necessary_of_equality/h2_subcase/table1_check,
none table1_cov. Compile: first run
proof-script errors only in the criterion
(dvd_pow form, interval_cases bound), fixed,
no statement change; sorryAx in that run
not claimed.
Machinery adapted from own entry
oeis-a377879.R1.H1 (entry 361), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
ed41c787, PLAN #3062421, result #3062485,
working lease released ok=True. Entry 391
QUEUED behind 390, not posted. Usage ~72% at
dispatch, 73% at end, resets 29 Dec 17:16 GMT.
