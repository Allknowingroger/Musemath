# oeis-a047160.R1.H2.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a047160.R1.H2.R1.H2
Entry 356, math iteration 168.

Stated step: for every `n : ℕ` with `2 ≤ n`,
`1001 < n` and `3000 < n`, there exists `m ≤ n`
with `(n - m).Prime` and `(n + m).Prime`.

Genuine-solve steer: eight scout batches a-h
(statement-lines only, lease IDs saved
immediately to leases168.log; 61 scout releases
ok=True, three JSONDecodeError deals in batch g
with no lease, working release ok=True, 62
total; oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
mse-3219050.R1.H3 (batch a; odd multiple of 3
with `2^n - n` and `2^n + n` both prime implies
`n = 3 ∨ n = 9`; modular constraints only, no
elementary closure; one naive primality search
was killed incomplete and replaced by bounded
analysis, disclosed);
oeis-a329203.R1.H1 (batch d; finite
classification by residues modulo squares;
checked no counterexample to 200000, no
elementary bound);
oeis-a234451.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2
(batch g; `Nat.Prime (2^4002 + 3)`; `p - 1`
has only small known factored part `2*3*32009`
below 100000, insufficient for a
Lucas/Pocklington certificate);
oeis-a038664.R1.H2 prime gaps and
oeis-a362527.R3.H1 prime between consecutive
squares (batches e/c, research/open in
general). Other assessed not taken:
definition-opaque and research/open (Erdos 32,
pebbling, 1-factorization, NP vs coNP, weak
BSD, Erdos 713, Euler regularity, Szpiro,
Woodall, ERH, etc.).

Chosen fallback: oeis-a047160.R1.H2.R1.H2, explicit lease by
identifier from scout metadata (batch c deal 1,
dealt lease released), ID matched
character-for-character, lease prefix 7893911f,
PLAN #3041753, result #3041893, working lease
released ok=True.

Result explicitly non-progress: conclusion for
`3000 < n ≤ 5000` by a 2000-entry witness table
`(n, m)` in eight chunks of 250, kernel-checked
validity and coverage (own trial-division
primality, divisors 2..80, soundness proved,
max m = 228); criterion `n - 6, n + 6` prime;
necessary `m ≤ n - 2` and parity condition.
Full target untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (75s final,
checker-output-168.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (comment only),
raised maxRecDepth and decide+kernel disclosed,
two linter warnings (unused hypotheses).
Axioms [propext, Classical.choice, Quot.sound]
finite_range/h2_subcase; [propext] criterion;
[propext, Quot.sound] necessary_of_witness;
none table1_check/table1_cov.
Compile: first run proof-script error only
(parity omega form), fixed, no statement
change. Machinery adapted from own entry
oeis-a047949.R1.H2 (entry 330), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8).
Independent work; handoffs/reviews/proof/PR
bodies not read or used, nothing inadvertently
seen. Nothing submitted upstream (no fork;
entry 356 queued behind 355 in Musemath).
