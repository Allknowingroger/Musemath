# oeis-a306240.R1.H3 — non-progress subcases (entry 374)

Stated step H3: every `n` is
`x^6 + y^3 + z*(z+1) + w*(w+1)` for some
`x ≤ 2`, `y z w`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases186.log`; 64 scout
releases ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a162657.R1.H2 (batch h) — `m` with
  denominator of `sigma(m)/m` equal to `p^a*q^b`,
  distinct primes, `a+b ≥ 3`. Sieve search
  `m ≤ 200000` found witnesses for most small
  `p,q ≤ 13`, `a,b ≤ 4` (often `m = p^a*q^b` or a
  small multiple), but cross-cancellations
  `p | sigma(q^b)`, `q | sigma(p^a)` defeat a
  uniform elementary construction. One inefficient
  divisor-sum search was killed incomplete and
  replaced by the sieve search, disclosed.
- OeisA1157.conjecture.R1.H1.R1.H1.R1.H1 (batch b)
  — equality of products `prod (1 - p^(-2u_p))`
  forcing `u_2 ≤ v_2`. 2-adic valuation gives
  `2(v_2-u_2) = sum over odd p of
  (v2(v_p)-v2(u_p))` by LTE, not sign-definite;
  no collisions in exponent search `2..8` for
  `s = {2,3}, {2,5}, {2,7}, {2,3,5}`, no
  elementary closure.
- mo-161095.R3.H2 (batch c) — `xy+1=c^2`,
  `uv+1=r^2`, `c<r` forcing
  `c^2(x+y+2c)+r ≠ r^2(u+v+2r)+c`. No equality
  for `c,r < 200` searched; ranges overlap
  (`4c^3 ≤ LHS ≤ c^4+2c^3`), no elementary
  closure.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A306240H3Subcases.lean`): conclusion for
`n < 2000` by a 2000-entry witness table
`(n, x, y, z, w)` in eight chunks of 250,
kernel-checked validity and coverage
(max `x=2`, `y=11`, `z=31`, `w=44`); criterion
`n = y^3 + z*(z+1)`; necessary bounds
`y^3, z*(z+1), w*(w+1) ≤ n` and parity
`n % 2 = (x^6 + y^3) % 2`. Full H3 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (13s
final, `checker-output-186.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no linter
warnings. Axioms exactly [propext, Quot.sound] for
finite_range/h3_subcase, [propext, Classical.choice,
Quot.sound] for criterion/necessary_of_witness,
[propext] table1_check, none table1_cov. Compile:
early proof-script errors only (parity omega form,
unqualified lemma name; sorryAx in those runs not
claimed), fixed, no statement change. Machinery
adapted from own entry oeis-a349661.R1.H2.R1.H2.R1.H1
(entry 368), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 9. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix d909bb61,
PLAN #3051939, result #3052017, working lease
released ok=True. Entry 374 QUEUED behind 373,
not posted. Usage ~65% at dispatch, 66% end,
resets 29 Dec 17:16 GMT.
