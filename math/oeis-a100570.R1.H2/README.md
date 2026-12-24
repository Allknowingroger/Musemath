# oeis-a100570.R1.H2 — subcases (entry 393, non-progress)

Stated step H2: for every odd `n >= 1024` with
no representation `n = k^2 + 2*q`, `q` prime,
there exist `k p q` with `p q` prime and
`n = k^2 + p*q`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases205.log; 64 scout releases ok=True,
working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- mse-3587363.R3.H2 (batch a) — n!+k=a^b
  under a small-prime-factor condition on k:
  square solutions are plentiful for small n
  (e.g. n=6,k=9; n=9,k=729), no elementary
  bound n<=k in general.
- oeis-a228947.R1.H3.R1.H2 (batch b) —
  sigma(m^2) != m^2+totient(m^2) for odd m
  with at least four prime factors, 3 not
  dividing m, some prime factor 1 mod 3: no
  equality for odd m<50000 searched; ratio
  sigma/m^2 crosses 1+prod(1-1/p), no
  elementary closure.
- oeis-a282459.R1.H2.R1.H2 (batch d) —
  composite 2n+1-2^k under congruence
  conditions (modulus 43730115 =
  3*5*11*13*19*29*37); no covering argument.
- mo-273976.R1.H2.R2.H1.R1.H2 (batch e) —
  Mersenne prime divisors: no counterexample
  for prime exponent <120 searched, no proof.
- oeis-a111677.R2.H1 (batch g) — prime ending
  in a given residue below q^2/10, Linnik-type.
- oeis-a062730.R2.H2.R2.H2 (batch h) —
  binomial arithmetic progression: no hits
  r<200 under the hypotheses, no closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A100570H2Subcases.lean`):
- conclusion for odd `1025 <= n <= 5023`
  (hypothesis not needed), by a 2000-entry
  witness table `(i, k, p, q)`, `n = 1025+2i`,
  `k` even, `p q` odd primes, in eight chunks
  of 250, kernel-checked validity and coverage;
  primality by own trial-division test
  (divisors `2..44`, soundness proved),
  max `k = 34`, `p = 67`, `q = 1669`;
- criterion: `n = 4 + p*q` with `p q` prime
  (take `k = 2`);
- necessary conditions on any witness:
  `k^2 <= n`, `p*q <= n`, `2 <= p`, `2 <= q`.
Odd `n > 5023` outside the criterion and the
full H2 are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(44s first run, `checker-output-205.txt`), no
sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel disclosed,
one linter warning (unused variable name).
Axioms exactly
[propext, Classical.choice, Quot.sound]
finite_range/h2_subcase, [propext]
criterion/table1_check, [propext, Quot.sound]
necessary_of_witness, none table1_cov.
Compiled first run, no statement change.
Machinery adapted from my own entry
oeis-a100570.R1.H1 (entry 358).

Disclosure: one bounded structural search
(sigma/totient and related, sympy) was killed
incomplete as too slow and replaced by the
bounded sieve searches reported above.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 20. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
c29ab90c, PLAN #3063652, result #3063689,
working lease released ok=True. Entry 393
QUEUED behind 392, not posted. Usage ~73% at
dispatch, 73% at end, resets 29 Dec 17:16 GMT.
