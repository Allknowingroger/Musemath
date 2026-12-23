# oeis-a306790.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a306790.R1.H2
Entry 345, math iteration 157.

Stated step H2: for every `n > 300`, there are
`x : ℤ`, `y z : ℕ`, `x ≠ 0`, with
`x * (3 * x + 1) / 2 + y * (y + 1) * (y + 2) / 2
  + z * (z + 1) * (z + 2) / 6 = n`
(integer divisions, all exact).

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases157.log; 62 scout releases
ok=True, two JSONDecodeError deals f1/f2 no
lease, working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2
(batch a; prime-condition prime counting —
search `x + y ≤ 60000` prime, `y ≥ 69`,
`2y < x`, maximum of
`π(x+y) − π(x) − π(y)` was `-5`, no elementary
proof);
CernyConjecture.cerny_conjecture.R3.H1
(batch d; abstract potential `h` for `n ≤ 6` —
reduction chain drops `h` by one each step,
but no elementary pair-merging bound
`(n-1)^2` found);
oeis-a085044.R1.H1.R1.H2 (batch e; divisor-count
existential — witnesses found for first
admissible `n` values, no general construction);
oeis-a007377.R1.H2 (batch a; zero decimal digit
in `2^k`, `k > 10^9` — largest no-zero case
below `10000` is `k = 86`, digit-conjecture
strength).
Other assessed not taken: definition-opaque
(OMA S, P, a, terms, iter, primeFactorCount/
rot8/nthPrime, fixedPoints/cutoff, language/
realStructure, IsUnitaryPerfect, etc.) and
research/open (NP vs coNP, Erdos396/470/1052/
125/9/44/142/288, Euler/Vlasov–Maxwell,
transcendence, 5-flow, Borsuk, monomial,
Sidon, Collatz, SHA finiteness, Berge, etc.).

Chosen fallback: oeis-a306790.R1.H2, explicit lease by
identifier from scout metadata (batch b deal 7,
dealt lease released), ID matched
character-for-character, lease prefix 4891bc68,
PLAN #3036547, result #3036600, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`300 < n ≤ 2300`, by a 2000-entry witness
table `(i, x + 100, y, z)`, `n = 301 + i`, eight
chunks of 250, kernel-checked
validity+coverage; criterion (`x = 1`);
necessary bounds (each term nonnegative and
at most `n`). Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (16s final,
checker-output-157.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), two unused-tactic linter
warnings, raised `maxRecDepth` and
`decide +kernel` disclosed.
Axioms: finite_range, criterion,
necessary_of_witness, h2_subcase
[propext, Classical.choice, Quot.sound];
table1_check, table1_cov none.
Compile: first runs proof-script errors only
(divisibility witnesses, implicit index/cast
forms, criterion rewrite, bounds conjunction),
fixed, no statement change. One bounded
Hardy–Littlewood search design was killed
incomplete and replaced by an optimised
search, disclosed. Machinery adapted from own
entry OeisA262824.conjecture_3.R1.H2
(entry 325), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 345 queued behind 344 in Musemath).
