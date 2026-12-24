# OeisA234642.conjecture.R2.H2.R1.H2 — non-progress subcases (entry 372)

Stated step H2: for every prime `t` with `11 ≤ t`
and `2000 < t`, there exists `p` with `5 ≤ p`,
`p < t`, `p` prime and `2*t-p` prime.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases184.log`; 63 scout
releases ok=True (one JSONDecodeError deal b6, no
lease), working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- arxiv-1906.05798.R1.H2.R3.H1 (batch a) — odd `n`,
  `sigma 1 n ≠ a*n` under reciprocal-sum and
  2-adic conditions; sieve search found the
  reciprocal condition holds for multiply-perfect
  `n<200000` (6, 28, 120, 496, 672, 8128, 30240,
  32760, all even), odd case is odd-multiply-perfect
  resistance, no elementary closure. One inefficient
  bounded search was killed incomplete and replaced
  by the sieve, disclosed.
- OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2 (batch g)
  — odd square `n`, at least five prime factors,
  sigma conditions implying False; mod-`r` conditions
  are consistent with `sigma 1 n = 2n-1`, no
  contradiction; no example with `n=m^2`, odd
  `m<20000`, at least five prime factors.
- oeis-a242241.R2.H1 (batch d) — prime divisor
  exceeding `n^4` of numerator of `sum 1/i^2`;
  no elementary closure.
- oeis-a051694.R1.H2 (batch g) — `p^2 ∤ fib (p+1)`,
  Wall–Sun–Sun-type, open.
- Green26.green_26.variants.open.R1.H2 (batch d) —
  permanent nonvanishing, research/open.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A234642H2Subcases.lean`): conclusion for every
`2000 < t ≤ 4000` (prime or not) by a 2000-entry
witness table `(t,p)` in eight chunks of 250,
kernel-checked validity and coverage, own
trial-division primality (divisors `2..90`,
soundness proved, max `p=173`); criterion
`2*t-5` prime (take `p=5`); necessary `5≤p`,
`p<t`, `p` odd. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (56s
final, `checker-output-184.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, three
linter warnings (unused hypotheses). Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion/necessary_of_witness/
h2_subcase; none table1_check/table1_cov. Compile:
first run proof-script error only (Odd vs `%2`
form; that run's sorryAx not claimed), fixed, no
statement change. Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix c328de78,
PLAN #3050738, result #3050835, working lease
released ok=True. Entry 372 QUEUED behind 371,
not posted. Usage 65% at dispatch, resets
29 Dec 17:16 GMT; end figure to be measured.
