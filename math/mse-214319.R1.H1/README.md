# mse-214319.R1.H1 — non-progress subcases (entry 370)

Stated step H1: for every `n` with `3 ≤ n` and
`Even n`, `2 ^ n ≤ 7 ^ n % 4 ^ n`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases182.log`; 63 scout
releases ok=True (one JSONDecodeError deal e4 with
no lease), working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a037065.R1.H2.R1.H2 (batch a) — prime with
  one digit raised to 7/8/9 implies a prime with
  one digit lowered; no same-number or covering
  argument found.
- oeis-a064591.R1.H1.R2.H3 (batch c) — odd-perfect
  Euler-form variant, a≡1 mod 4, a≥5; ratio/mod-4
  constraints do not close elementarily.
- Erdos931 exists_prime variant (batch d) —
  prime-factor sets of two intervals; Stormer-type
  resistance.
- WieferichPrime step (batch e) — p≥2^64,
  p²∣2^e+1; search-bound, open in general.
- oeis-a339907.R1.H1 (batch g) — Carmichael
  k·φ(n)≠n-1, 3≤ω(n)≤14; φ(n)/n can be <1/2, no
  size closure.
- Chosen target itself: remainder <2^n would give
  |(7/4)^n-q|<(1/2)^n, exponential Diophantine
  approximation, no elementary closure.
- Rest definition-opaque or research/open.

Result — explicitly non-progress subcases
(`Mse214319H1Subcases.lean`):

- conclusion for even `4 ≤ n ≤ 4002`, by a
  2000-entry kernel-checked table in eight chunks
  of 250, own binary `powmod` proved equal to
  `7 ^ n % 4 ^ n`;
- criterion: decomposition `7^n = q*4^n + r`,
  `r < 4^n`, `2^n ≤ r` gives the conclusion;
- necessary: even `n ≥ 2` remainder ≡1 mod 8,
  hence odd.

Full H1 untouched. Lean/Mathlib 4.33.1,
`lake env lean` exit 0 (10s final,
`checker-output-182.txt`), no
sorry/admit/native_decide (comment only), raised
maxRecDepth and `decide +kernel` disclosed, one
linter warning (unnecessarySeqFocus). Axioms
exactly [propext, Classical.choice, Quot.sound]
powmod_eq/finite_range/necessary_of_witness/
h1_subcase; [propext, Quot.sound]
criterion/table_chunk0. Compile: early runs
proof-script errors only (rewrite hitting e/2,
interval_cases bound, Even destructuring, sq/congr
forms), fixed, no statement change; those runs'
sorryAx not claimed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 22. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix 55f4e343,
PLAN #3049926, result #3050022, working lease
released ok=True. Entry 370 QUEUED behind 369,
not posted. Usage ~63% at dispatch, resets
29 Dec 17:16 GMT; end figure measured by parent.
