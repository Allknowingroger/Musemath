# OeisA236998.conjecture_2.R1.H2 — non-progress subcases (entry 379)

Stated step H2: for every `n > 5000` there is
`k` with `0 < k`, `2 * k < n` and
`IsSquare (k.totient * (n - k).totient + 1)`.

Genuine attempt (bounded, honest): eight sequential
scout batches a-h, statement-lines only, lease IDs
saved immediately to `leases191.log`; 61 scout
releases ok=True (three JSONDecodeError deals
a4/h0/h2, no lease), working release ok=True, 62
total; oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a397340.R1.H2 (batch a) — greedy
  squarefree sequence frontier; no elementary
  closure.
- mo-326123.R1.H2 (batch b) — Wieferich-type
  `p^2 | 2^(p-1)-1`, `p != 1093, 3511`, against
  `p^2 | n`, `n | 2^n+2`; only Wieferich primes
  below 20000 are 1093 and 3511 in search, no
  elementary general proof.
- oeis-a398768.R1.H1.R1.H3 (batch c) — digit
  product times digit sum dividing `k`, digits
  in {3,5,7,9} containing 5, odd length, ending
  5; no example of length <= 7 searched, no
  elementary closure.
- oeis-a141823.R1.H2 (batch d) — continuant
  representation of odd `n` with digits 1..5;
  reverse search finds representations for all
  odd `n < 5000`, no elementary construction.
- OeisA113609.conjecture.R1.H2 (batch f) —
  `p^k + 2 = b^l` implies `b` prime power;
  Catalan-type resistance.
- oeis-a260406.R1.H2 (batch g) — even `m` not a
  power of two, not both `m^2-1 | 2^m-1` and
  `m^4-1 | 2^m-1`; first divisibility holds for
  m = 36, 456, 1296, ... below 20000 but never
  both in search, no elementary closure.
- mse-214319.R1.H2 (batch h) — `2^n <= 7^n mod
  4^n` for odd `n >= 3`; holds for odd `n < 1000`
  searched, no elementary proof.
- oeis-a282135.R1.H1 (batch g) — ternary
  Goldbach; explicit lease returned
  reported_solved_elsewhere, skipped, no claim.
- Rest definition-opaque or research/open
  (Berge knots, unit vector flows, weak BSD,
  Frankl, Turan hypergraphs, Kneser-Poulsen,
  twin primes, etc.).
- One inefficient bounded search was killed
  incomplete and replaced by leaner bounded
  searches, disclosed.

Result — explicitly non-progress
(`A236998H2Subcases.lean`): conclusion for
`5000 < n <= 7000` by a 2000-entry
witness/factorisation-certificate table
`(i, k, s, fac k, fac (n-k))`, `n = 5001 + i`,
eight chunks of 250, kernel-checked validity
and coverage (own trial-division primality
divisors 2..83, soundness proved; totient
computed from the certified factorisation by
a proved lemma; max k=976, max s=1601);
criterion `IsSquare ((n-1).totient + 1)` (take
`k = 1`, `2 < n`); necessary conditions
`k < n`, `1 <= s`, `s^2 <= n^2 + 1`.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (31s
final, `checker-output-191.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion/necessary_of_witness/
h2_subcase, [propext] table1_check, none
table1_cov. Compile: a first kernel design
computing Nat.totient directly on a 250-entry
slice was OOM-killed and replaced by the
factorisation-certificate design; early runs
of the certificate design had proof-script
errors only (conjunction projections, IsSquare
form, index bound), fixed, no statement
change; sorryAx in those runs not claimed.
Trial-division machinery adapted from own
entry oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 29. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
cd10f4c0, PLAN #3054914, result #3055253,
working lease released ok=True. Entry 379
QUEUED behind 378, not posted. Usage 68% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
