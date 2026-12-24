# oeis-a401145.R1.H2 — non-progress subcases (entry 376)

Stated step H2: for every even `n ≥ 4` there is a
finset `s` of positive naturals with sum `n` and
`n + ∏ x ∈ s, x` prime.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases188.log`; 63 scout
releases ok=True (one JSONDecodeError deal d1, no
lease), working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a401145.R1.H2 itself (batch b) — two-element odd
  partitions `{a, n-a}` give `n + a*(n-a)` prime;
  ten simple partition families left 956 even
  `n < 5000` uncovered, no parametric family;
  one inefficient exhaustive partition search was
  killed incomplete and replaced by the bounded
  family search, disclosed.
- oeis-a014573.R1.H2.R2.H1 (batch d) — Euclid
  subset-product prime outside a finite set of
  primes `1 mod 6` containing 7, 13, 43; closing
  `{7,13,43}` under the operation added 7 primes,
  then 199 more, no finite closure counterexample
  and no elementary proof.
- oeis-a338790.R1.H1.R1.H1.R1.H1 (batch e) —
  `rad n ^ 2 = sigma 1 n`, `n % 4 = 2`, forcing
  `n = 1782`; only solution below 200000 searched
  is 1782, ratio/valuation analysis gave no
  elementary bound.
- oeis-a236966.R1.H1 (batch f) — Sophie Germain
  `q = 2r+1`, `2^p - 1` nonsquare mod q for some
  prime `p < q/2`; p=2,3,r never work under the
  hypotheses (Legendre symbols), witnesses at
  p=5..23 in search, no elementary closure.
- mo-80690.R2.H1 (batch h) — Egyptian `4/p` for
  listed residues mod 9240; sample primes in each
  residue searched, no parametric identity.
- Rest definition-opaque or research/open.

Result — explicitly non-progress
(`OeisA401145H2Subcases.lean`): conclusion for
even `4 ≤ n ≤ 2002` by a 1000-entry witness table
`(i, a)`, `n = 4 + 2i`, `s = {a, n-a}`, `a` odd
(max a=45), four chunks of 250, kernel-checked
validity and coverage (own trial-division
primality divisors 2..283, soundness proved,
max prime value 79903); criterion `2n-1` prime
(take `s = {1, n-1}`); necessary conditions:
any witness consists of odd elements, is
nonempty, and has at least two elements.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (51s
final, `checker-output-188.txt`), no
sorry/admit/native_decide (comment only),
maxRecDepth and decide+kernel disclosed, one
linter warning (deprecated push_neg). Axioms
exactly [propext, Classical.choice, Quot.sound]
for finite_range/criterion/necessary_of_witness/
h2_subcase, none table1_check/table1_cov.
Compile: first run proof-script errors only
(trial bound, entry projections, criterion
inference, dvd omega form; sorryAx in that run
not claimed), fixed, no statement change.
Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 22. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix 822f9820,
PLAN #3053178, result #3053310, working lease
released ok=True. Entry 376 QUEUED behind 375,
not posted. Usage 67% at dispatch, resets
29 Dec 17:16 GMT; end figure to be measured
by parent.
