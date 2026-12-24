# mo-65487.R3.H2 — non-progress subcases (entry 373)

Stated step H2: for every `z > 0` with
`ArithmeticFunction.sigma 1 (2*z-1) = 3*z`, if
`2*z-1` is not a prime power then `Even z`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases185.log`; 64 scout
releases ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- mo-461219.R2.H1.R1.H1 (batch b) — sigma
  valuation hypotheses forcing `2*q^k-1` prime;
  bounded search `q<200`, `2≤k≤6` found no case
  meeting the valuation hypothesis, no elementary
  closure. One inefficient background search was
  killed incomplete and replaced by the bounded
  search, disclosed.
- oeis-a067843.R1.H1.R1.H2 (batch c) — squarefree
  `N` coprime to 6, all prime factors `≡2 mod 3`,
  at least 33 of them, `N ≠ 2*totient N+3`; ratio
  `prod p/(p-1)` over the 33 smallest such primes
  is about 2.0033, just above the required 2, but
  no elementary exact closure.
- OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H3
  (batch d) — `1+sigma(b^2) ≠ 2*b^2` for odd `b`
  with seven prime factors; ratio bounds do not
  close elementarily.
- Brocard.brocard_conjecture.R2.H2.R1.H2 (batch c)
  — prime between consecutive squares, open.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`Mo65487H2Subcases.lean`): structural conclusion
whenever some `p ∈ (2*z-1).primeFactors` has odd
factorisation exponent, by sigma parity; conclusion
for `0 < z ≤ 2001` by a 1001-entry
factorisation-certificate table for odd `z` in four
chunks of at most 250, kernel-checked validity and
coverage (own trial-division primality, divisors
`2..63`, soundness proved); necessary condition
that odd `z` satisfying the equation has all
factorisation exponents even. Remaining case and
full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (16s
final, `checker-output-185.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, no linter
warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
finite_range/criterion_odd_exponent/necessary_of_odd/
h2_subcase/table1_check; none table1_cov. Compile:
early proof-script errors only (parity cast,
length-case lemma names, coverage omega, table
slice missing last entry; sorryAx in those runs not
claimed), fixed, no statement change. Machinery
adapted from own entry oeis-a377879.R1.H1
(entry 361), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 22. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix cf491662,
PLAN #3051267, result #3051449, working lease
released ok=True. Entry 373 QUEUED behind 372,
not posted. Usage ~65% at dispatch, resets
29 Dec 17:16 GMT; end figure to be measured.
