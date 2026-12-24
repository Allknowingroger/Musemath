# oeis-a070931.R1.H1.R2.H1 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a070931.R1.H1.R2.H1
Entry 353, math iteration 165.

Stated step H1: for every `u z : ℕ` with `5 ≤ u`,
`u` even, and every prime divisor `p` of
`u ^ 3 + 1` satisfying `p = 2 ∨ p % 4 = 1` and
`p ∣ u + 1 ∨ p % 12 = 1`, `z ^ 2 ≠ u ^ 5 + u ^ 3 + 1`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases165.log; 64 scout releases
ok=True, working release recorded in
POSTING-165.md; oeis-a092938/a188542 not
re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a000720.R2.H1 (batch a; prime-counting
inequality, no counterexample searched);
oeis-a099143.R1.H1.R1.H2 (batch b; factorial
divisibility, no example `m < 60`, `k < 5000`);
oeis-a058914.R1.H2 (batch e; functional equation
fixed points);
mse-4498168.R1.H2 (batch g; eighth powers);
OeisA255916.conjecture_1.R1.H2 (batch g; ternary
form); and this target (batch f): the identity
`z ^ 2 + u ^ 2 = (u ^ 2 + 1) * (u ^ 3 + 1)` suggests
a Gaussian-integer descent, but `u ^ 2 + 1` need
not have a unique sum-of-two-squares
representation, and no elementary closure was
found; search found `z ^ 2 = u ^ 5 + u ^ 3 + 1`
only for `u = 0, 4` among `u < 2000000`, both
excluded by the hypotheses.  An initially
attempted factorisation of `u ^ 5 + u ^ 3 + 1`
was wrong and abandoned, disclosed.
Other assessed not taken: definition-opaque
and research/open (Feasible, IsNormalInBase,
HasPathDecomposition, leastStart, ModTotientEq,
IsQuadraticallyPerfect, stage, a362460,
IsOneOrOddPrime/IsPractical, ERH, Szpiro,
Collatz/Lychrel, BSD, etc.).

Chosen fallback: oeis-a070931.R1.H1.R2.H1,
explicit lease by identifier from scout
metadata (batch f deal 0, dealt lease
released), ID matched character-for-character,
lease prefix 5768c949, PLAN #3040225,
result note and working release recorded in
POSTING-165.md.

Result explicitly non-progress: necessary
conditions (hypotheses force `u % 4 = 0`; any
solution has `u % 3 ≠ 2`, `z` odd,
`Nat.Coprime z u`, and
`z ^ 2 + u ^ 2 = (u ^ 2 + 1) * (u ^ 3 + 1)`), and
the conclusion for even `6 ≤ u ≤ 2000`, by a
998-entry table `(i, s)`, `u = 6 + 2 * i`, four
chunks of at most 250, kernel-checked
`s ^ 2 < u ^ 5 + u ^ 3 + 1 < (s + 1) ^ 2` plus
coverage.  Full H1 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (8s final,
checker-output-165.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: not_all_prime_dvd_mod_four_eq_one,
u_mod_four_eq_zero, necessary_of_solution,
finite_range, h1_subcase
[propext, Classical.choice, Quot.sound];
table1_check [propext]; table1_cov none.
Compile: first runs proof-script errors only
(wrong factorisation attempt abandoned before
any claim; mod/parity/dvd/table-membership
forms), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 2).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 353 queued behind 352 in Musemath).
