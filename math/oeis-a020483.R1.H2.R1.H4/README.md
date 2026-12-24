# oeis-a020483.R1.H2.R1.H4 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a020483.R1.H2.R1.H4
Entry 359, math iteration 171.

Stated step H4: for every `n : ℕ` with
`5500 < n`, there exists a prime `p` with
`p + 2 * n` prime.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases171.log; 64 scout releases
ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a338472.R1.H2.R1.H2 (batch c; Giuga-type
criterion `n | 1 + sum_{i<n} i^(n-1)` implies
prime for odd `n` not divisible by 3 — every
prime divisor `p` of `n` forces
`(p-1) | (n-1)` and `n/p = 1 [MOD p]`, i.e.
Carmichael-plus-Giuga conditions; no composite
example below 5000 searched, no elementary
closure);
OeisA249609.conjecture.R1.H2.R1.H2.R1.H2
(batch b; evil binomial coefficient — no bad
even non-evil non-power-of-two `n < 500`
searched under the standard evil definition,
smallest working `k` usually 2, no proof;
definition not in extracted statement);
mse-3202090.R1.H2.R1.H1 (batch e; exponential
Diophantine `p^n - p = q^m - q`, collision
`3^7 - 3 = 13^3 - 13` found in search, no
elementary classification);
oeis-a388012.R1.H2.R2.H1 (batch h; sigma
equation — no hit for `u < 20000`, `a ≤ 11`
searched, ratio near `10/9`, no closure);
mo-480370.R2.H2 (batch d; union-closed
Frankl variant), oeis-a111677.R1.H2.R1.H1
(batch c; prime ending in `m`).
Other assessed not taken: definition-opaque
and research/open (Erdos107/142/238/470/644/
749/824/835/972/1052/1135, Caccetta-Haggkvist,
Cayley Hamiltonicity, weak BSD, Mumford-Tate,
Rule30/Collatz-type, OMA definitions, etc.).

Chosen fallback: oeis-a020483.R1.H2.R1.H4,
explicit lease by identifier from scout
metadata (batch g deal 6, dealt lease
released), ID matched character-for-character,
lease prefix d15e938e, PLAN #3043210,
result #3043278, working lease released
ok=True.

Result explicitly non-progress: conclusion
for `5500 < n ≤ 7500` by a 2,000-entry witness
table `(n, p)` in eight chunks of 250,
kernel-checked validity plus coverage;
primality by own trial-division test
(divisors `2..130`, soundness proved),
max `p = 151`; criterion `3 + 2 * n` prime
(take `p = 3`); necessary conditions
`p % 2 = 1` and `2 * n < p + 2 * n`.
Full H4 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (1m41s final,
checker-output-171.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, criterion, h4_subcase
[propext, Classical.choice, Quot.sound];
necessary_of_witness [propext, Quot.sound];
none table1_check/table1_cov.
Compile: first full run exit 0, no statement
change. Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 5).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 359 queued behind 358 in Musemath).
