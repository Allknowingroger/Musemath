# oeis-a022552.R1.H2 — non-progress subcases

Stated H2: for every `n` with `500 < n`,
there exist `x y z` with
`n = x ^ 2 + y ^ 2 + z ^ 3` or
`n = x ^ 2 + y ^ 2 + z ^ 3 + 2`.

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for `500 < n ≤ 2500`, by a
2000-entry witness table `(n, x, y, z, e)`
(`e ∈ {0, 2}`) in eight chunks of 250,
kernel-checked validity and coverage
(max witness `z = 13`); criterion
(`n = x ^ 2 + 1 + z ^ 3` or
`n = x ^ 2 + 2 + z ^ 3`); necessary bounds
(`x ^ 2 ≤ n`, `y ^ 2 ≤ n`, `z ^ 3 ≤ n`).
The full H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h (cap ~8). Structural
candidates analysed/searched, released,
no claim: opg-giugas-conjecture-on-primality.R2.H2
(Giuga-type sum; CRT reduces to a number
both Carmichael and Giuga, search to
2·10^6 empty, no elementary closure);
oeis-a030701.R1.H1 (zero digit in `4 ^ n`
for listed residues mod 1250; no fixed
digit position forced, digit-conjecture
strength); arxiv-2511.19744.R2.H1.R1.H2
(prime-step unboundedness; greedy
5, 55, 1265, … needs Euclid/Sophie-type
prime values); mo-490051.R2.H2
(union-closed averaging; plain averaging
over k insufficient for small sets);
oeis-a006018.R1.H2.R1.H1 (mex array bound);
Erdos1191.erdos_1191.parts.i.R1.H2
(Sidon annulus step). Other assessed not
taken: definition-opaque (a, trib, step,
reverse, x/prime/a, Green40.f_tilde,
IsSidon, ShapeMatrix/HasRegularMorley,
Trajectory/fiber/lastGap, Q/f,
cayley/IsConvexBody, distToNearestInt,
OeisA196698.a, OMA definitions) and
research/open (Erdos30/1052/971/470/604/
583/700/210, Ramsey Cayley, Weaire-Phelan,
Bugeaud, Dirichlet L zeros, P=BPP,
Cohen-Lenstra, Hodge, Zagier MZV,
Parshin, Mandelbrot frontier,
Caccetta-Haggkvist, no-three-in-line,
Higman PORC, etc.).

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (14s final,
checker-output-143.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), no linter warnings,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range and
h2_subcase [propext, Quot.sound];
criterion [propext];
necessary_of_witness [propext, Quot.sound];
table1_check [propext]; table1_cov none.
Compile: first run proof-script error only
(entry destructuring in
conclusion_of_entryOk), fixed, no statement
change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
16). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 331 queued behind 330 in Musemath).
