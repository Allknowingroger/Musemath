# oeis-a336701.R1.H1.R1.H2 — non-progress subcases (entry 387)

Stated step H2: for every `k > 0` even,
`ArithmeticFunction.sigma 1 k ≠ 4 * k + 2`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases199.log; 64 scout releases ok=True,
working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Erdos850.erdos_850.R2.H1 (batch c) — y>=5,
  >=4 prime factors of y(y+1)(y+2), rad+5<=y;
  no y<5000000 searched, min rad/y=4.375
  at y=48, abc-type resistance.
- mse-3099983.R1.H1 (batch d) — rational
  square sets X,Y size 4, x+y-1 square;
  no K44 with denominators <=30 searched;
  larger graph search killed incomplete
  and replaced by bounded search, disclosed.
- oeis-a222219.R1.H1 (batch g) — prime pair
  2^k-d, 2^k+18-d in listed residues;
  no small covering prime <500 for any
  case, Dickson-type.
- oeis-a242223.R2.H1 (batch f) — harmonic
  numerator a<rad(a)^2; naive search
  killed incomplete, no closure.
- Chosen target itself: sigma(k)=4k+2 has
  no even solution k<200000 searched, ratio
  >4 examples exist, parity/modular checks
  give no elementary closure.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A336701H2Subcases.lean`): conclusion for
even `2 ≤ k ≤ 2000`, by a 1000-entry
factorisation-certificate table in four
chunks of 250, kernel-checked validity and
coverage (own trial-division primality,
divisors `2..45`, soundness proved; sigma
computed from certified factorisation by a
proved multiplicativity lemma); criterion
when `sigma 1 k` is odd, in particular
`k = 2^a`; necessary condition that equality
forces `sigma 1 k` even. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(14s final, `checker-output-199.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no
linter warnings. Axioms exactly [propext,
Classical.choice, Quot.sound] finite_range/
criterion_odd_sigma/criterion_pow_two/
necessary_of_equality/h2_subcase/table1_check,
none table1_cov. Compile: early runs
proof-script errors only (extra sum_congr,
geometric-sum form, Odd omega form), fixed,
no statement change; sorryAx in those runs
not claimed. One compile attempt was killed
after >6min under system load and replaced
by the 14s verified run, disclosed.
Machinery adapted from own entry
oeis-a377879.R1.H1 (entry 361), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 7. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
7f5406b2, PLAN #3059843, result #3060301,
working lease released ok=True. Entry 387
QUEUED behind 386, not posted. Usage 71% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
