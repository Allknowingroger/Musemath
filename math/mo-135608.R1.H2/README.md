# mo-135608.R1.H2 — non-progress subcases (entry 385)

Stated step H2: for every `n > 200` there are
`k > 0` and prime `p` with
`8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases197.log; 63 scout releases ok=True (one
JSONDecodeError deal g3, no lease), working
release ok=True, 64 total; oeis-a092938/a188542
not re-leased. Structural candidates
analysed/searched, released, no claim:
- OeisA1157.conjecture.R1.H1.R1.H2 (batch d) —
  product over a finite prime set of
  (1-p^(-r*u_p)) distinct when exponents
  differ somewhere, u_p>=2, r odd prime; no
  collision for prime sets from {2,3,5,7},
  exponents 2..5, r=3,5 searched, but
  numerator/denominator factorisation gives
  no elementary uniqueness proof.
- oeis-a132129.R1.H1 (batch f) — prime with
  n-1 distinct base-n digits for n>3; random
  permutation witnesses found for every
  4<=n<=40 searched, no general construction.
- OeisA17666.conjecture.R1.H1 (batch a) — odd
  perfect numbers, sigma(b)!=2b for odd b>1;
  open, no elementary exclusion.
- oeis-a218867.R2.H1.R1.H4 (batch c) —
  cousin-prime representation for m>=8333;
  verified in bounded range searched, but
  general form is Dickson-type, no proof.
Rest definition-opaque or research/open.
One inefficient bounded search (naive digit
search) was killed incomplete and replaced
by the bounded searches above, disclosed.

Result — explicitly non-progress
(`Mo135608H2Subcases.lean`): conclusion for
`200 < n ≤ 2200`, by a 2000-entry witness
table `(n, k)` in eight chunks of 250,
kernel-checked validity and coverage (own
trial-division primality, divisors `2..96`,
soundness proved; max k=66, max p=6701);
criterion `4 * n + 1` prime (take `k = 1`);
necessary conditions `(2 * k - 1) ^ 2 < 8 * n + 3`,
`p ≤ 4 * n + 1`, `2 ≤ p`. Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (26s
final, `checker-output-197.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed,
no linter warnings.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/criterion/h2_subcase,
[propext, Quot.sound] necessary_of_witness,
[propext] table1_check, none table1_cov.
Compile: first run proof-script error only
(trial-division bound 9409 vs list to 96,
fixed to 9216), no statement change; sorryAx
in that run not claimed.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 25. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
f3039b2a, PLAN #3058805, result #3058888,
working lease released ok=True. Entry 385
QUEUED behind 384, not posted. Usage ~69% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
