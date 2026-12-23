# oeis-a282135.R1.H2.R1.H1 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a282135.R1.H2.R1.H1
Entry 346, math iteration 158.

Stated step H1: for every `k ≥ 2`, there are
`a b` with `6 * a + 1` and `6 * b + 5` prime and
`a + b + 1 = k`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases158.log; 62 scout releases
ok=True, one JSONDecodeError deal c7 no lease,
batch g deal 7 interrupted by a service restart
with lease unsaved, disclosed, working release
ok=True, 63 total; oeis-a092938/a188542 not
re-leased).
Structural candidates analysed/searched,
released, no claim:
Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R2.H2
(batch a; radical bound
`C * (r+1)^3 <= rad((r+1)(2r+1)(2r+3))^2`
eventually — the three factors are pairwise
coprime and the ratio
`rad(...)^2/(r+1)^3` had minimum about `17.3`
for `r < 20000`, but simultaneous prime-power
values resist an elementary bound; one bounded
search design timed out and was replaced by the
bounded search, disclosed);
mo-80690.R2.H2 (batch b; Egyptian fraction
`4/p` for `p % 9240` in `[2041,2521,3361,5161]`
— first denominator `(p+3)/4` leaves `3/(p*x)`
with no divisor split for sample primes, no
parametric identity found);
oeis-a340462.R1.H2 (batch e; square conditions
— solutions of `m^2+n^2=(24t+1)(12t+1)` with
`6 | n` searched for `t < 2000`, the
`8(m^2-n^2)+1` square condition held only
rarely, e.g. `t = 1, 19, 342`, no elementary
closure);
oeis-a240809.R1.H2 (batch f; Q-like recurrence
bound, standard sequence has `f(m)-m <= 1` for
`m < 500`, no induction closure from the stated
hypotheses);
Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H3
(batch h; product of five consecutive integers
equal to 12 times another such product, no
solutions for `n < 50000`, no elementary
valuation closure);
oeis-a343973.R2.H2 (batch h; `3*2^j-1` prime
implies `3*2^(j+1)-1` composite for listed
`j % 60` — no fixed small factor pattern in
search, one bounded factor search was killed
incomplete and replaced, disclosed).
Other assessed not taken: definition-opaque
(T, a, prime, D, EffectiveABC, Digraph,
IsSemiprime, RectFree, f, Trajectory/fiber,
fourier/spectralEntropy, P, a, etc.) and
research/open (Agrawal, odd perfect, Vizing,
Scholz, entropy-influence, Artin L-functions,
Erdos99/773/385/470/30/853/1030/358/1073/64,
Giuga, etc.).

Chosen fallback: oeis-a282135.R1.H2.R1.H1, explicit lease by
identifier from scout metadata (batch a deal 0,
dealt lease released), ID matched
character-for-character, lease prefix 26f0bb77,
PLAN #3036871, result #3036978, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`2 ≤ k ≤ 2001`, by a 2000-entry witness
table `(k, a)`, eight chunks of 250,
kernel-checked validity+coverage (own
trial-division primality, divisors `2..110`,
soundness proved, max `a = 26`); criterion
(`6 * k - 7` prime, take `a = 1`); necessary
conditions (`1 ≤ a`, `a ≤ k - 1`, `b ≤ k - 1`).
Full H1 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (57s final,
checker-output-158.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), one unused-variable linter
warning, raised `maxRecDepth` and
`decide +kernel` disclosed.
Axioms: finite_range, criterion,
necessary_of_witness, h1_subcase
[propext, Classical.choice, Quot.sound];
table1_check, table1_cov none.
Compile: first run proof-script errors only
(range-append rewrite, prime-one case), fixed,
no statement change. Machinery adapted from own
entry oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 7).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 346 queued behind 345 in Musemath).
