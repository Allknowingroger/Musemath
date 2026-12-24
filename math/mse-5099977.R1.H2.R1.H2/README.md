# mse-5099977.R1.H2.R1.H2 — non-progress subcases (entry 381)

Stated step H2: for every `n > 1150` there is
`k` with `1 ≤ k ≤ n`, `n + k` prime and
`n * k + 1` prime.

Genuine attempt (bounded, honest): eight sequential
scout batches a-h, statement-lines only, lease IDs
saved immediately to `leases193.log`; 63 scout
releases ok=True (one JSONDecodeError deal g1,
no lease), working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- OeisA17666.conjecture.R1.H2.R3.H1 (batch b) —
  odd b with at least 8 prime factors, odd k>=3,
  sigma(b) != k*b; smallest such b (product of
  first 8 odd primes) has sigma(b)/b = 2.498,
  but abundancy grows with more prime factors,
  so no elementary size closure (odd multiperfect
  resistance).
- oeis-a397705.R1.H2 (batch c) — Lemoine-conditional
  p+2q=m, m%6=3, p<=q; Lemoine hypothesis not in
  extracted statement, ordering p<=q not forced
  elementarily.
- Erdos853.erdos_853.parts.i.R1.H2.R1.H2 (batch c) —
  exact prime gap 2k for k>=54; no gap 108..140
  among primes below 200000 searched, Polignac-type.
- oeis-a262669.R1.H2.R1.H2 (batch h) — totient-sum
  coprime-pair count, n>=60; holds 60<=n<=150
  searched with tight ratio 1.0 at n=73, no
  elementary construction.
- oeis-a160595.R1.H2.R1.H2 (batch d),
  oeis-a285848.R2.H2 (batch h) — structural
  conditions resist elementary closure.
- Rest definition-opaque (a320447Set, prefixed,
  IsSemiprime, a, gCeil/gFloor, UsesDigits, f) or
  research/open (GRH-type Erdos770, Sidon, SRG 99,
  Kaplansky, Serre uniformity, etc.).

Result — explicitly non-progress
(`M5099977H2Subcases.lean`): conclusion for
`1150 < n ≤ 3150` by a 2000-entry witness table
`(n, k)`, eight chunks of 250, kernel-checked
validity and coverage (own trial-division
primality, divisors 2..744, soundness proved;
max k=176, max n*k+1=438439);
criterion `n + 2`, `2 * n + 1` prime (k=2, 2≤n);
necessary conditions `1 ≤ k`, `k ≤ n`,
`2 ≤ n + k`, `2 ≤ n * k + 1`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (1m44s
final, `checker-output-193.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion/h2_subcase, [propext]
necessary_of_witness, none table1_check/
table1_cov.
Compile: early runs proof-script errors only
(decide Pairwise timeout on 661-list, replaced
by List.pairwise_le_range'; conjunction
projection forms), fixed, no statement change;
sorryAx in those runs not claimed.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 10. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
a3d220b6, PLAN #3056271, result #3056725,
working lease released ok=True. Entry 381
QUEUED behind 380, not posted. Usage 69% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
