# oeis-a303389.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a303389.R1.H2
Entry 354, math iteration 166.

Stated step H2: for every `n : ℕ` with `200 < n`,
if `1 < n` then there exist `a b c d : ℕ` with
`a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c + 5 ^ d = n`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases166.log; 63 scout releases
ok=True, one JSONDecodeError deal a7 with no
lease, working release ok=True, 64 total;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
oeis-a230030.R1.H1.R1.H2 (batch c; base-5 digit
of `25*k^2+32*k+10` exceeding 1; no
counterexample `k < 1000000`, modular forcing
does not close elementarily);
mo-111422.R2.H2 (batch e; `x^p != 2` modulo
`2^p-1` under prime-divisor hypothesis; local
solvability at each prime divisor matches the
hypothesis, no elementary closure);
oeis-a014197.R1.H1.R3.H2 (batch f; totient
duplicate under divisibility hypotheses;
swap constructions `y = x/N*(N+1)` for
`N+1` prime work only when `N+1` does not
divide `x`, no unconditional closure);
oeis-a235363.R1.H2 (batch g; Giuga-type sum
for odd squarefree composite; per-prime
reduction to Carmichael plus Giuga conditions,
searched to `2000000`, no elementary closure);
oeis-a130012.R1.H2.R1.H1 (batch e; finite
cube-sum set existence) and
OeisA111291.colton_conjecture.R1.H4.R1.H1
(batch b; prime-counting lower bound).
Other assessed not taken: definition-opaque
and research/open (FlagMap, D, Immortal,
IsCoveringCode, lovaszThetaOddCycle, GP/IsCap,
polygonal, test/N, Navier-Stokes, Shannon
capacity, Sidorenko, Chvatal toughness,
Cunningham chains, Cerny, etc.).

Chosen fallback: oeis-a303389.R1.H2,
explicit lease by identifier from scout
metadata (batch f deal 3, dealt lease
released), ID matched character-for-character,
lease prefix 5a9808b9, PLAN #3040673,
result #3040720, working lease released
ok=True.

Result explicitly non-progress: conclusion
for `200 < n <= 2200` by a 2,000-entry witness
table `(a,b,c,d)` in eight chunks of 250,
kernel-checked validity plus coverage
(max `a,b <= 65`); criterion (`c=d=0` case);
necessary bounds (each summand at most `n`,
`2 <= n`). Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (28s final,
checker-output-166.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), no linter warnings, raised
`maxRecDepth` and `decide +kernel` disclosed.
Axioms: finite_range, necessary_of_witness,
h2_subcase [propext, Classical.choice,
Quot.sound]; criterion, table1_check [propext].
Compile: first runs proof-script errors only
(getD form, interval_cases bound, existential
omega), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 354 queued behind 353 in Musemath).
