# mse-4571438.R1.H2.R1.H2 — non-progress subcases (entry 378)

Stated step H2: for every prime `q > 30150`
there are odd primes `p1 p2` with
`q = 3 * (p1 - 1) + p2`. (Distinct variant
from mse-4571438.R1.H2, entry 269.)

Genuine attempt (bounded, honest): eight sequential
scout batches a-h, statement-lines only, lease IDs
saved immediately to `leases190.log`; 61 scout
releases ok=True (three JSONDecodeError deals
c2-c4, no lease), working release ok=True, 62
total; oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a346275.R1.H2 (batch b) — repunit
  `R_n + 2*10^i` composite for some `i < n`,
  `n > 1000`; covering primes 7/17/19/23/29/
  47/59/61 (orders of 10: 6/16/18/22/28/46/
  58/60) each work unless their order divides
  `n`, when `R_n = 0` mod p and the expression
  is a unit multiple, so no finite prime
  covering closes it; no elementary proof.
- oeis-a336943.R1.H2 (batch g) — avoidance of
  prime divisors `p = 1 mod 4`, `p <= B`, of
  `44745755^4 + 2^(4n+2)`; bad `n` is one
  residue class modulo ord_p(16) per solvable
  `p`, but the counting sum of `1/ord` over
  solvable `p <= 100000` is about 2.86 > 1,
  and bad residues cover all classes modulo
  3, 5 and 7 in search; no elementary closure.
- Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1
  (batch d) — Collatz descent for listed
  residue classes mod 27 and mod 16384;
  collatzStep definition not in the extracted
  statement, so no full claim.
- oeis-a006521.R1.H1.R1.H2 (batch d) —
  Wieferich-type `p^2 | 2^(p-1)-1`, `p = 1
  mod 8`, ord_p(2) = 2 mod 4, against
  `p | 2^n+1` for odd `n` divisible by 3 with
  `n | 2^n+1`; order 2-adic valuation is
  consistent (v2 = 1), no elementary closure.
- oeis-a090086.R1.H2 (batch a) and
  mo-139058.R2.H2 (batch a) — existential/
  sequence prime conditions, no elementary
  construction or contradiction found.
- Rest definition-opaque or research/open
  (weak BSD, Ryser, Wieferich finite check,
  total colouring, Meyniel, ERH, prime gaps,
  Selberg class, etc.).

Result — explicitly non-progress
(`Mse4571438H2Subcases.lean`): conclusion for
prime `30150 < q <= 32149` by a 1000-entry
witness table `(i, p1, p2)`, `q = 30151 + 2i`
(dummy entries where `3 | q`, impossible for
such a prime; max p1=67, max p2=32143), four
chunks of 250, kernel-checked validity and
coverage (own trial-division primality
divisors 2..179, soundness proved); criterion
`q-6` odd prime (take `p1 = 3`); necessary
conditions `3 <= p1`, `3 <= p2`, `p2 <= q-6`.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (41s
final, `checker-output-190.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, one
linter warning (deprecated push_neg). Axioms
exactly [propext, Classical.choice, Quot.sound]
for finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: early runs proof-script errors only
(prime_dvd_prime_iff_eq argument order/form;
sorryAx in those runs not claimed), fixed, no
statement change. One inefficient bounded
search for oeis-a346275 was killed incomplete
and replaced by the bounded covering analysis,
disclosed. Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 10. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix 05707934,
PLAN #3054295, result #3054426, working lease
released ok=True. Entry 378 QUEUED behind 377,
not posted. Usage ~67% at dispatch, 68% end,
resets 29 Dec 17:16 GMT.
