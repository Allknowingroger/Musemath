# oeis-a104246.R1.H2 — non-progress subcases

Stated H2: for every `n` with `300 < n`
and `1 ≤ n`, there exists `x : Fin 5 → ℕ`
with `∑ i, x i * (x i + 1) * (x i + 2) / 6 = n`
(sum of five tetrahedral numbers).

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for `300 < n ≤ 2300`, by a
2000-entry witness table `(i, a, b, c, d, e)`
for `n = 301 + i` in eight chunks of 250,
kernel-checked validity and coverage;
criterion (`n = tet a + m`, `m ≤ 4`);
necessary conditions (`tet (x i) ≤ n`,
`x i ≤ n`). Full H2 untouched.

Genuine attempt: eight sequential scout
batches a-h (cap ~8, statement-lines only,
lease IDs saved immediately to
leases145.log; 62 scout releases ok=True;
two JSONDecodeError deals a7/c3 no lease;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
mse-4887134.R1.H2.R2.H2 (batch b;
Proth-type primality for 3*2^k+1 with
small-factor exclusions; base-2 pow
condition holds for k<=3000 only at
Miller-Rabin prime cases, no
counterexample, order argument does not
close elementarily);
MagicSquares.exists_magic_square_squares.R2.H1
(batch d; three Pythagorean triples with
equal leg product and hypotenuse squares
in AP; search c<=200000, 3348 products
with >=3 triples, no hit);
Erdos935.erdos_935.parts.iii.R1.H2.R2.H2
(batch h; Pell-type t=b*z^2, b|a implies
t<=a; search d<500, no counterexample,
needs Pell classification);
oeis-a109799.R1.H2 (batch f; Mersenne and
Wagstaff prime implies p<=127; small
factors found for Wagstaff numbers at
several Mersenne exponents >127, not all).
Other assessed not taken: definition-
opaque (f, consecutiveTerms, Rep, R,
IsUniversal/listed, a, IsLexEarliest/r,
revAdd, eligible/near/occurs, NGap, c,
OMA definitions, etc.) and research/open
(Erdos variants, Kneser-Poulsen, RH,
Yang-Mills, BSD, Goldbach, Collatz,
Hofstadter Q, etc.).

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (15s final,
checker-output-145.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), no linter warnings,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range, criterion,
necessary_of_witness, h2_subcase
[propext, Classical.choice, Quot.sound];
table1_check and table1_cov none.
Compile: first runs proof-script errors
only (tet_ge nlinarith, single_le_sum
unification), fixed, no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
16). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 333 queued behind 332 in Musemath).
