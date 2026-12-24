# oeis-a282318.R1.H2 — non-progress subcases (entry 377)

Stated step H2: for every `n > 300` (and `n > 10`)
there are a prime `p` and a squarefree non-prime
`m` with `n = p + m`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases189.log`; 63 scout
releases ok=True (one JSONDecodeError deal g2, no
lease), working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a281622.R1.H1 (batch a) — odd superperfect
  `sigma (sigma n) = 2n`; no odd example below
  200000 searched, parity/ratio analysis gave no
  elementary exclusion.
- oeis-a247791.R1.H2 (batch b) — `q` prime,
  `2q-1` a square, `sigma (sigma (2q-1))` prime
  implies Mersenne; searched square roots to
  5000, sigma-sigma never prime in range, no
  elementary closure.
- oeis-a177900.R1.H1 (batch c) — prime `p >= 11`
  with no distinct primes `q != r`, `1+q+r=p`,
  implies a proper-divisor-sum witness; no
  representation failure for `p < 5000` searched
  (Goldbach-type), no elementary closure.
- oeis-a066426.R2.H1 (batch e) — totient equation
  with `o` having at least seven prime factors
  other than 3; bounded search found no candidate
  satisfying the hypotheses, no elementary proof.
- Erdos340.erdos_340.variants._33_mem_sub.R2.H2
  (batch g) — greedy Sidon gap at most 45 beyond
  index 87; definition not in extracted statement,
  standard greedy sequence searched to 200 terms
  with best gap 61, no claim.
- oeis-a294652.R1.H2 (batch h) — digit sum of
  `4^k-1` below `3k` for `k > 460`; definition
  not in extracted statement, base-10 digit sum
  verified in search for `461 <= k < 3000`, no
  elementary bound.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`OeisA282318H2Subcases.lean`): conclusion for
`300 < n <= 2300` by a 2000-entry witness table
`(i, a, b)`, `n = 301 + i`, `m = a * b` with
`a != b` prime (max a=11, max b=79, max m=187)
and `p = n - m` prime (max p=2293), eight chunks
of 250, kernel-checked validity and coverage
(own trial-division primality divisors 2..47,
soundness proved); criterion `n-6` prime (take
`m = 6`); necessary conditions `2 <= p`,
`1 <= m`, `m <= n-2`, `p <= n-1`.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (35s
final, `checker-output-189.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, two
linter warnings (deprecated push_neg). Axioms
exactly [propext, Classical.choice, Quot.sound]
for finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: early runs proof-script errors only
(cancel lemma form, Bool-and projections;
sorryAx in those runs not claimed) and one
compile interrupted by a service restart with
empty output, rerun; fixed, no statement change.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 14. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix 7f318d33,
PLAN #3053627, result #3053800, working lease
released ok=True. Entry 377 QUEUED behind 376,
not posted. Usage ~67% at dispatch, resets
29 Dec 17:16 GMT; end figure to be measured
by parent.
