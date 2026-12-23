# oeis-a046927.R1.H1.R1.H2 — non-progress subcases

Stated H2: for every `n` with `5 < n`,
`Odd n` and `5000 < n`, there exist primes
`p q` with `n = p + 2 * q`.

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for odd `5000 < n ≤ 8999`, by a
2000-entry witness table `(i, q)` for
`n = 5001 + 2 * i` in eight chunks of 250,
kernel-checked validity and coverage
(primality by own trial-division test,
divisors 2..100, soundness proved, max
`q = 109`); criterion (`n - 6` prime,
`q = 3`); necessary conditions (`p` odd,
`2 * q < n`, `q < n`). Full H2 untouched.

Genuine attempt: eight sequential scout
batches a-h (cap ~8, statement-lines only,
lease IDs saved immediately to
leases144.log; all scout releases ok=True;
one JSONDecodeError deal e3 no lease;
oeis-a092938/a188542 not re-leased).
Structural candidates analysed/searched,
released, no claim:
mse-5097283.R1.H2 (batch a;
3^(n+1) mod 2^n inequality, holds
n<=2000 except 1,2,5,10, equivalent to
fractional part of 3*(3/2)^n staying away
from 1, Diophantine-hard);
oeis-a272930.R1.H1 (batch a; existential
sigma(sigma(k))=5k, no witness k<200000);
oeis-a092356.R1.H1 (batch c; even
abundancy with odd m, only k=2 found
(a=1,m=3) for m<200000, odd-multiperfect
strength); oeis-a390380.R1.H2.R1.H2
(batch d; bounded x^2+y^2-z^2=p^2*m,
floor-sqrt remainder parity obstruction,
no elementary construction).
Other assessed not taken: definition-
opaque (IsSidon, A, recordsThrough, step,
IsRepresentable, cand/IsComposite, a,
OMA definitions, etc.) and research/open
(Erdos418/28/41/30/657/873/945/723/128,
BSD, GRH Selberg, Szpiro, Kakeya, Turan,
Green17/31, Ramsey, Singmaster, etc.).

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (46s final,
checker-output-144.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), no linter warnings,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range, criterion,
necessary_of_witness, h2_subcase
[propext, Classical.choice, Quot.sound];
table1_check and table1_cov none.
Compile: first runs proof-script errors
only (trial-division range bound, entry
index bound, Odd form), fixed, no
statement change. Machinery adapted from
own entry oeis-a047949.R1.H2 (entry 330).

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
11). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 332 queued behind 331 in Musemath).
