# OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H2 — non-progress subcases (entry 390)

Stated step H2: for every odd `m ≥ 15` that
is not a prime power,
`¬ (sigma 1 (m^2) ∣ m^2 * sigma 0 (m^2))`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases202.log; 63 scout releases ok=True
(one JSONDecodeError deal e0, no lease),
working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- Kourovka.20.51.kourovka_20_51.R1.H1.R1.H2
  (batch a) — p*d+1=r^e, p+d prime implies
  some odd prime s<p+d with s*(p+d-s)+1
  prime; 12 examples found searched (mostly
  e=3), s=3 often works but 3q-8 is not
  always prime, no elementary construction.
- oeis-a307512.R1.H1 (batch b) — least
  k>2^n with 2^(k-1)=1 mod (2^n-1)k is
  prime for odd n; verified prime for odd
  n<=15 searched (k=13,41,197,523,2069,
  8243,32911), but minimality gives no
  elementary compositeness exclusion.
- BeaverMathOlympiad problem 8 (batch f) —
  orbit step from (88,102) reaches
  x=y/2+1; no hit in 2,000,000 iterates
  searched, values grow, no invariant found.
- mo-514243.R1.H1 (batch g) — binomial
  partial-sum total nonzero under kappa
  constraints; sign/pairing arguments do
  not close elementarily.
- OeisA80101.conjecture.R3.H2 (batch d) —
  prime between min(p^i,2^d) and
  max(q^j,2^d) when the latter is <2*min;
  Bertrand gives a prime below 2*min but
  not below max, no elementary closure.
- Chosen target itself: primitive prime
  divisor of (p^(2e+1)-1)/(p-1) for a prime
  factor p^e of m is 1 mod (2e+1), but it
  may divide m or sigma 0 (m^2) through
  other exponents, so no elementary closure;
  no counterexample odd m<2000 searched.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`A1599H2Subcases.lean`): conclusion for odd
`15 ≤ m ≤ 2013` (prime-power hypothesis not
needed), by a 1000-entry
factorisation-certificate table in four
chunks of 250, kernel-checked validity and
coverage (own trial-division primality,
divisors `2..45`, soundness proved; sigma 1
and sigma 0 of the square from the certified
factorisation by proved multiplicativity
lemmas); criterion: conclusion for every
odd prime power `m = p^e`, `e ≥ 1`; necessary
condition: a counterexample with `m ≥ 15`
odd forces `2013 < m` and `m` not a prime
power. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(15s final, `checker-output-202.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion_prime_pow/
necessary_of_dvd/h2_subcase/table1_check,
none table1_cov. Compile: early runs
proof-script errors only (sigma lemma
k-restriction, prime-power coprimality and
mod-p sum forms, IsPrimePow prime
conversion), fixed, no statement change;
sorryAx in those runs not claimed.
Machinery adapted from own entry
oeis-a377879.R1.H1 (entry 361), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 7. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
c8823c92, PLAN #3061901, result #3062045,
working lease released ok=True. Entry 390
QUEUED behind 389, not posted. Usage 72% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
