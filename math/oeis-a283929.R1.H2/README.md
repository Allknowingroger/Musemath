# oeis-a283929.R1.H2 — subcases (entry 400, non-progress)

Stated step H2: for every `n` with `300 < n`,
if `30 < n` then there exist `t p q` with `t`
prime, `t - 2` or `t + 2` prime, `p q` prime,
`p < q`, and `t + p * q = n`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases212.log; 62 scout releases ok=True
(two JSONDecodeError deals b3/b4, no lease),
working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- oeis-a234361.R1.H2 (batch a) — totient-prime
  form 2^a*3^b+1: holds 122<=n<=2121 searched,
  witnesses up to 255 digits, no elementary
  construction / feasible primality certificate.
- Superperfect.twoFivePerfect.R1.H1 (batch b) —
  sigma equation: no equality for p<=200,
  e in {4,9}, u<300 searched, no closure.
- oeis-a066023.R3.H2.R1.H1 (batch b) — seventh-
  power divisibility under size hypotheses:
  no elementary closure found.
- mse-3587363.R1.H2.R1.H1 (batch e) —
  (p+j)!+p perfect power, j! = 1 mod p:
  no example p<=500 searched, p-adic valuation
  at least 2 by Wilson, no full exclusion.
- OeisA234642.conjecture.R3.H2 (batch e) —
  m=p^a q^b (p+q-1): holds all m%4=3,
  15<=m<=4015 searched, no construction.
- oeis-a338790.R1.H2 (batch h) — rad(n)^2 =
  sigma(n), 4|n, a prime to first power:
  no example n<200000 searched, ratio crosses 1,
  no elementary closure.
- oeis-a246914.R1.H2 (batch h) — sigma(2p+1)
  = p*k+3, k>=5: no example p<=50000 searched,
  no elementary closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A283929H2Subcases.lean`):
- conclusion for `300 < n ≤ 2300` by a
  2000-entry witness table `(n, t, p, q)` in
  eight chunks of 250, kernel-checked validity
  and coverage (own trial-division primality,
  divisors 2..80, soundness proved, max t=433,
  max q=1129);
- criterion `n = 5 + p*q`, p<q prime;
- necessary bounds on any witness.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(48s final, `checker-output-212.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, no linter warnings in final run.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion/
necessary_of_witness/h2_subcase; none
table1_check/table1_cov.
Compile: early runs proof-script errors only
(entryOk projections, interval_cases bound,
range' membership, omega nonlinear bound),
fixed, no statement change; those runs'
sorryAx not claimed. Machinery adapted from
own entry oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 15. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
d1a38c46, PLAN #3073618, result #3073847,
working lease released ok=True. Entry 400
QUEUED behind 399, not posted. Usage ~75% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
