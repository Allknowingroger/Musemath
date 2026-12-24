# Erdos287.erdos_287.R2.H1 — non-progress subcases (entry 375)

Stated step H1: there exists `N₀` such that for
every `N ≥ N₀` there is a prime `p` with
`N ≤ p ≤ 2 * N` and `(p + 1) / 2` prime.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases187.log`; 64 scout
releases ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- mo-461219.R2.H1 (batch a) — totient of
  `2*(q^k)^2` dividing sigma of `4*(q^k)^2-1`
  forcing `2*q^k-1` prime. Hypothesis held only
  for (q,k)=(2,4),(3,3) among primes q<100,
  k=2..5 searched, both with prime conclusion;
  no elementary implication found.
- oeis-a387060.R1.H2 (batch b) — not both
  `16*3^k ± 1` prime for k%60 in [21,33,45].
  No fixed prime divisor for either side from
  factors of 3^60-1 or sign-flip factors of
  3^120-1; both composite at k=21,33,45 but
  `16*3^81-1` is prime, no covering closure.
- Erdos366.erdos_366.R1.H1.R1.H1 (batch d) and
  oeis-a394555.R2.H1 (batch d) — existential
  Diophantine targets; bounded searches
  (squarefree b,d<200, u/b<500; small primes/
  exponents) found no witness.
- oeis-a176934.R1.H2 (batch a) —
  `7^(2^a)+10^(2^a)` composite for a≥23; no
  prime divisor below 200000 for a=23..29
  searched, no elementary factorisation.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`Erdos287H1Subcases.lean`): conclusion for
`79 ≤ N ≤ 2078` by a 2000-entry witness table
`(N, p)` in eight chunks of 250, kernel-checked
validity and coverage (own trial-division
primality divisors 2..64, soundness proved,
max p=2137); criterion via prime q with
`2q-1` prime in range; necessary witness
conditions and any valid threshold `N₀ ≥ 79`
(conclusion fails at N=78). Full H1 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (45s
final, `checker-output-187.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/necessary_of_witness/failure_78/
necessary_threshold/h1_subcase,
[propext, Quot.sound] criterion, none
table1_check/table1_cov. Compile: early
proof-script errors only (trial bound edge case,
entry projection, odd-prime lemma form, interval
cases; sorryAx in those runs not claimed), fixed,
no statement change. Machinery adapted from own
entry oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 17. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix e015dbd7,
PLAN #3052603, result #3052739, working lease
released ok=True. Entry 375 QUEUED behind 374,
not posted. Usage 66% at dispatch, 67% end,
resets 29 Dec 17:16 GMT.
