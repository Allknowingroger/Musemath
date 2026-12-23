# OeisA262824.conjecture_4.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/OeisA262824.conjecture_4.R1.H2
Entry 344, math iteration 156.

Stated step H2: for every `n > 4999`, there
exist `w x y z` with
`n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases156.log; 64 scout releases
ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a213536.R1.H2.R2.H1 (batch a; gcd
dynamical sequence, `30 ∣ m` — numerically
the second block increments are all `1`, with
invariant `x_m mod p ∉ {3, 7}` for primes
`p ∣ m` (`x_m ≡ 2 mod 3`, `x_m mod 5 ∈
{0, 1, 4}` in tests), but no elementary
formalisable closure found);
oeis-a246914.R1.H2.R1.H2 (batch f; sigma
equation `sigma 1 (2 * p + 1) = p * k + 3` —
only `k = 3` occurs for primes `p < 200000`,
abundancy/Sophie-type obstruction, no closure);
oeis-a168545.R1.H2 (batch h; quadratic
`25k^2+(23+4b)k+(5+2b) = p^e`, `b ≤ 1`, odd
`e ≥ 3` — no solutions for `k < 200000`,
between-squares only excludes `e` even);
OeisA236998.conjecture_1.R2.H2.R1.H2 (batch g;
totient-product square with `x + y = c * p` —
no elementary construction found).
Other assessed not taken: definition-opaque
(T, collatzStep, first/Y/rowList, EdgeColorable/
palette, IsHarmonic, step, octahedral,
HasHadamard, q/r, a, Achilles/rad, F, C, f,
A, IsUnitaryPerfect, etc.) and research/open
(Collatz, P vs NP, Artin/ERH, Nakayama,
Erdos456/642/385/155/52/1052, list colouring,
three cubes, Selfridge, Marshall Hall,
Bunyakovsky, Hadamard, prime counting bound,
Chebyshev theta bound, Erdős–Faber–Lovász,
Fermat–Catalan, Pierpont primes, BSD,
Hilbert 15th, etc.).

Chosen fallback: OeisA262824.conjecture_4.R1.H2, explicit lease by
identifier from scout metadata (batch f deal 2,
dealt lease released), ID matched
character-for-character, lease prefix 6fcb6074,
PLAN #3036162, result #3036212, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`4999 < n ≤ 6999`, by a 2000-entry witness
table `(i, w, x, y, z)`, `n = 5000 + i`, eight
chunks of 250, kernel-checked
validity+coverage; square criterion; necessary
bounds. Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (17s final,
checker-output-156.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, necessary_of_witness,
h2_subcase [propext, Quot.sound];
criterion_square, table1_check [propext];
table1_cov none.
Compile: first run proof-script error only
(checkEntry coefficient `3 * z ^ 4` not updated
to `6 * z ^ 4` in generator, fixed), no
statement change. Machinery adapted from own
entry OeisA262824.conjecture_3.R1.H2
(entry 325), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 29).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 344 queued behind 343 in Musemath).
