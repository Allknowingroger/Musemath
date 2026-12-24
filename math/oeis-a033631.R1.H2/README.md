# oeis-a033631.R1.H2 — non-progress subcases (entry 389)

Stated step H2: for every `M ≥ 1000`, there
exists `p > M` with `p` prime and `(p - 1) / 2`
prime.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases201.log; 63 scout releases ok=True
(one JSONDecodeError deal d0, no lease),
working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- oeis-a339624.R1.H2.R1.H2 (batch a) —
  n^k not palindrome for 25<n<=40, k>10;
  Pal definition not in extracted statement,
  and no palindrome found for k<2000 searched
  under the standard decimal reading, but
  k is unbounded and no elementary closure.
- mo-30590.R1.H2 (batch b) — prime-counting
  pi(m+n)<=pi(m)+pi(n) for 69<=m<=n; no
  counterexample m,n<2000 searched, but
  Chebyshev-type bounds in Mathlib do not
  close it elementarily.
- oeis-a309397.R1.H2 (batch b) — harmonic
  numerator not divisible by n^2 for odd
  composite non-prime-power n; no
  counterexample odd n<300 searched,
  harmonicNum definition opaque and the
  p-adic argument does not formalise
  elementarily here.
- UnionClosed tight case (batch h) — element
  in exactly half of a union-closed family,
  some element in at least half of the
  subfamily avoiding it; verified by brute
  force on ground sets of size 3 and 4
  (18 and 116 cases, no counterexample),
  but the minimal-set map is not injective
  in general and no elementary proof found.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A033631H2Subcases.lean`): conclusion for
`1000 ≤ M ≤ 2999`, by a 2000-entry witness
table `(M, p)` in eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors `2..55`,
soundness proved, max `p = 3023`); criterion
(restated witness); necessary conditions
`p` odd and `1000 < p`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(72s, first run, `checker-output-201.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/necessary_of_witness/
h2_subcase, [propext] criterion, none table1_check/
table1_cov. No compile errors.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 16. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
ec01ff4a, PLAN #3061536, result #3061600,
working lease released ok=True. Entry 389
QUEUED behind 388, not posted. Usage ~71% at
dispatch, 72% at end, resets 29 Dec 17:16 GMT.
