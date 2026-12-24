# oeis-a245305.R1.H2 — non-progress subcases (entry 388)

Stated step H2: for every `M ≥ 1000`, there
exists `k > M` with `4k+1`, `4k+3` and `6k+5`
all prime.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases200.log; 63 scout releases ok=True
(one JSONDecodeError deal d1, no lease),
working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Erdos1113.erdos_1113.R1.H2 (batch a) —
  u with no prime p<=B dividing
  44745755^4*2^(4u+2)+1; witnesses u=1 for
  B<=100, u=4 for B<=199 searched, but
  simultaneous avoidance over all p<=B has
  no elementary CRT/counting closure found
  (bad residues are one class modulo
  ord_p(16), orders not coprime).
- oeis-a076445.R1.H1 (batch b) — not all of
  n,n+1,n+2 powerful for n%36=7; no example
  n<200000 searched, no modular forcing
  found (Powerful definition not in
  extracted statement).
- oeis-a160595.R1.H1 (batch g) — Lehmer
  totient: odd squarefree composite n,
  totient n does not divide n-1; no example
  n<200000 searched; two-prime case is
  elementary by size, general case is the
  open Lehmer problem, no closure.
- oeis-a331234.R1.H2.R1.H1 (batch d) — Pell
  prime pair; Pell definition not in
  extracted statement, and for the standard
  Pell solutions u^2=2v^2+1 the first pair
  (41,29) is both prime, so the link to m
  is essential and opaque here.
- oeis-a110464.R1.H1 (batch c) — sigma-ratio
  powers p^t vs q^t; equality would give a
  multiplicative log relation, no elementary
  closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A245305H2Subcases.lean`): conclusion for
`1000 ≤ M ≤ 2999`, by a 2000-entry witness
table `(M, k)` in eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors `2..140`,
soundness proved, max `k = 3229`); criterion
(restated witness); necessary condition
`k % 3 = 1` and `1000 < k`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(2m28s final, `checker-output-200.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/necessary_of_witness/
h2_subcase, [propext] criterion, none table1_check/
table1_cov. Compile: first two runs proof-script
errors only (entryOk projections, prime-3
argument order), fixed, no statement change;
sorryAx in those runs not claimed.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
4adc9306, PLAN #3060708, result #3061150,
working lease released ok=True. Entry 388
QUEUED behind 387, not posted. Usage ~71% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
