# Oppermann.oppermann_conjecture.R1.H2.R1.H2 — non-progress subcases

Stated H2: for every `m` with `1000 ≤ m`,
there is `d` with `1 ≤ d ≤ m`, `d % 2 = 1`
and `(m * (m + 1) + d).Prime`, and there
is `d` with `1 ≤ d ≤ m`, `(m + d) % 2 = 0`
and `((m + 1) ^ 2 + d).Prime`.

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for `1000 ≤ m ≤ 1999`, by a
1000-entry certificate table
`(i, d1, a1, fac1, d2, a2, fac2)` in four
chunks of 250, kernel-checked validity and
coverage (`fac` factorises `p - 1` into
primes `≤ 5000`, own trial-division
soundness proved; `a` a Lucas witness via
own powmod and Mathlib `lucas_primality`;
max `d = 172`, max `a = 47`); criteria
(any odd prime in each interval gives the
conclusion, the parity conditions being
automatic); and necessary conditions
(witness primes odd and above `m ^ 2`).
The full H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h (cap ~8). Structural
candidates analysed/searched, released
with notes, no claim:
mo-301039.R1.H1 (central-binomial sums
forcing small primes to be q-th power
residues; no counterexample `p < 200000`,
closure needs effective
Chebotarev/character sums, note
#3029051); mo-239499.R1.H2 (`N = n^2 + 4`
Euler pseudoprime base 2; no composite
example odd `n < 2000000`, no elementary
proof, note #3029052);
oeis-a222424.R1.H3.R1.H1 (twin-like
finiteness; 48 of 138 allowed `k < 5000`
uncovered by primes `≤ 2000`, no covering
set, note #3028827); oeis-a002383.R1.H2
(repunit prime also of form
`(c^r+1)/(c+1)`; no solutions in search,
vacuity is Nagell–Ljunggren-type, note
#3028979); oeis-a307792.R1.H2 (digit
product of triangular number; only
`n = 5` up to `10^18` in the allowed
form). The rest definition-opaque or
research/open. Trial-division/powmod/
Lucas machinery adapted from my own entry
oeis-a053001.R2.H1 (entry 312).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (97s final,
checker-output-141.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), four linter warnings,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range,
criterion, necessary_of_witness and
h2_subcase [propext, Classical.choice,
Quot.sound]; table1_check [propext];
table1_cov none. Compile: first runs
proof-script errors only (obtain pattern
nesting, have-type inference, parity
omega, maxRecDepth in finite_range),
fixed, no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
17). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 329 queued behind 328 in Musemath).
