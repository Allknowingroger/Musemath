# oeis-a047949.R1.H2 — non-progress subcases

Stated H2: for every `n` with `2 ≤ n` and
`1001 < n`, there exists `m ≤ n` with
`n - m` and `n + m` both prime.

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for `1001 < n ≤ 3001`, by a
2000-entry witness table `(n, m)` in eight
chunks of 250, kernel-checked validity and
coverage (primality by own trial-division
test, divisors `2..80`, soundness proved;
max witness `m = 183`); criterion
(`n - 6, n + 6` prime, with `6 ≤ n`);
necessary conditions (`m ≤ n - 2` and
`m % 2 = 1 - n % 2 ∨ n - m = 2`).
The full H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h (cap ~8). Structural
candidates analysed/searched, released,
no claim: mo-446494.R3.H2 (four rational
polynomials, cubes summing to `x + 4`;
meet-in-the-middle search over small
linear coefficients/denominators empty,
no elementary closure); oeis-a087564.R1.H1
(Wilson-type factorial prime gap);
OeisA259667.conjecture_2.R1.H1 (base-3
digit of `4^j`, `3^15 ≤ j ≤ 3^45`);
oeis-a003185.R1.H1 (cusp-form dimension
formula). Other assessed not taken:
definition-opaque (a, T, x, Eligible/
Adjacent/position, hypercube, g, p,
primeMoebiusCount/artinConstant,
IsConstruction/sumPrefix,
countRepresentations, FirstMultiple/
value/Blocked, Good/Shape, Attained,
OeisA214560.a, P, d, counts, OMA
definitions) and research/open
(Heilbronn, Erdos207/41/70/1052/626/114/
408/724/64/686, Green-Tao, Navier-Stokes,
evasiveness, distinct subset sums,
Wilson primes, Berge-Fulkerson, cycle
double cover, fusible numbers, etc.).

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (47s final,
checker-output-142.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), one linter warning,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range and
h2_subcase [propext, Classical.choice,
Quot.sound]; criterion [propext];
necessary_of_witness [propext, Quot.sound];
table1_check/table1_cov none. Compile:
first runs proof-script errors only
(trial-division range bound, odd-mod form,
parity statement corrected to opposite
parity), fixed, no statement change to
the posed H2. Machinery adapted from own
entry oeis-a047949.R3.H3, disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
17). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 330 queued behind 329 in Musemath).
