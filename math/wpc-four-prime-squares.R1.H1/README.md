# wpc-four-prime-squares.R1.H1 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/wpc-four-prime-squares.R1.H1
Entry 343, math iteration 155.

Stated step H1: there exists `N` such that
for every `n ≥ N` with `n % 48 = 4`, there
exist primes `p q r s` with
`n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases155.log; 62 scout releases
ok=True, two JSONDecodeError deals b6/h4 with
no lease, working release ok=True, 63 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a267824.R1.H3 (batch c; Wolstenholme-
converse binomial congruence — odd
non-prime-power `n`, `binom (2n-1) (n-1)`
not `1` mod `n^2`; no counterexample for
`n < 2000`, Lucas/valuation arguments do not
close elementarily);
oeis-a056851.R1.H2.R1.H1 (batch a; factorial
`n ^ 3 - n` under residue conditions mod
128/9/5/7 — no example for odd `n < 200000`,
valuation arguments do not close);
oeis-a248008.R1.H3 (batch f; sigma
existential — hypotheses satisfiable e.g.
`n = 6, 12, 14`, small witnesses exist, no
general construction found);
Erdos853.erdos_853.parts.i.R1.H2 (batch a;
exact prime gap `2 * k` for every `k` —
gaps become rare, many `k ≤ 2000` have no
example below 600000, prime-gap strength).
Other assessed not taken: definition-opaque
(h, a/gpf/c, A019565/A285332, recurring/table,
Excludes, a088387, psi, a/collatzSteps,
IsRepresentable, P, HasPowerSum, Constructible,
IsHarmonic/BoundedAboveOnPortion, OMA
definitions, etc.) and research/open
(Erdos30/396/723/40/470/940/743/1052/325/142/654,
Reed, Legendre, multicolour Erdos-Hajnal,
Mumford-Tate, kissing number, Hilbert 16th,
Vitushkin, Marshall Hall, Mandelbrot,
transcendence, pebbling, Latin transversal,
unique games, Ramsey, Mersenne/Wagstaff,
four prime squares itself, 3-edge-colouring,
etc.).

Chosen fallback: wpc-four-prime-squares.R1.H1, explicit lease by
identifier from scout metadata (batch g deal 7,
dealt lease released), ID matched
character-for-character, lease prefix 604e54fb,
PLAN #3035828, result #3035882, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`n = 48 * t + 4`, `1 ≤ t ≤ 2000`
(`52 ≤ n ≤ 96004`, `n % 48 = 4`), by a
2000-entry witness table `(t, p, q, r, s)`,
eight chunks of 250, kernel-checked
validity+coverage (primality by own
trial-division test, divisors `2..20`,
soundness proved, max prime 307); criterion
(`n = p^2+q^2+r^2+4`, take `s = 2`); necessary
conditions (each prime square at most `n`,
parity equation). Full H1 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (22s final,
checker-output-155.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, criterion, h1_subcase
[propext, Classical.choice, Quot.sound];
necessary_of_witness [propext, Quot.sound];
table1_check [propext]; table1_cov none.
Compile: first runs proof-script errors only
(And-projection nesting in conclusion_of_entryOk,
fixed with obtain pattern), no statement change.
Trial-division machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 48).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 343 queued behind 342 in Musemath).
