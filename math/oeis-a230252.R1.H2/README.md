# oeis-a230252.R1.H2 — subcases (entry 655, explicitly non-progress)

Stated step H2: for every natural `n` with
`1 < n` and `890 < n`, there exist positive
`x y` with `x + y = n`, `2*x+1` prime,
`x^2+x+1` prime and `y^2+y+1` prime.

Maths iteration 219 (2026-12-30), double
thinking time / genuine solve, all-of-GitHub
search. Fresh scout batch a returned
`steps_paused` on two consecutive deals, so
dealing stopped; no leases taken/released, no
working lease/notes. Chosen from stored scout
metadata (cancelled iteration 213 batch a
deal 5, othersWorking 0, points 22), ID
matched character-for-character.

Genuine attempt: outside Lean, witnesses for
every `891 <= n <= 20000`, no failure.
Admissible fixed `x` (both `2*x+1` and
`x^2+x+1` prime) below 200: 33 values from
`1, 2, 3, 5, 6, 8, 14, 15, 20, 21`; first five
cover 9857/19110 of `891 <= n <= 20000`,
first ten 14355, all 33 cover 18689. No fixed
finite `x` set closes it; prime values of
`y^2+y+1` at `y = n - x` are needed, a
prime-constellation problem with no
elementary/Mathlib route found. Full H2
untouched.

Result — explicitly non-progress subcases
(`OeisA230252H2Subcases.lean`): conclusion
for `890 < n <= 2890` by 2000-entry witness
table `(n, x, y)`, eight chunks of 250 by
`interval_cases`, primality `norm_num`-
certified, max `x = 755`, max `y = 2885`,
max prime `8326111`; criterion from
admissible `x < n` with `(n-x)^2+(n-x)+1`
prime; necessary conditions (`x, y < n`; each
of `x, y` is `1` or not `1 mod 3`).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(62s final, `checker-output-219.txt`), no
sorry/admit/native_decide (comment only), no
linter warnings final run. Axioms
[propext, Classical.choice, Quot.sound]
chunk1/finite_range/h2_subcase/
mod_three_of_prime/necessary_of_witness,
[propext, Quot.sound] criterion. Earlier
compiles proof-script errors only (mod
rewrite, deprecated push_neg; plus an OOM
probe of a discarded trial-division design,
redesigned to norm_num certificates), fixed,
no statement change, sorryAx in those runs
not claimed.

Crowding (all-of-GitHub exact ID/title,
PRs/issues/repos/code path, metadata only,
filtered programmatically, no
bodies/fragments): exact oeis-a230252.R1.H2
no standalone exact-title match (5 returned,
all child steps incl. open PR #267718
R1.H2.R1.H1, titles only), no exact proof
code path, non-duplicate at exact level;
variant crowded, 12 title matches (1 open),
code paths incl. sibling proof
proofs/oeis-a230252.R1.H1.lean, reductions
oeis-a230252.R1.lean and
oeis-a230252.R1.H2.R1.lean, child proof/
reduction paths on upstream main, and a
dossier path in oneski/left-to-solve-dossiers,
paths only. Repos search 1 returned, no
variant name match. Handoffs/reviews/proof/
PR bodies not read/used; nothing upstream,
no fork/gh. Entry 655 QUEUED behind 649-654
(head 648 posted), not posted. Usage 82% at
dispatch (resets 5 Jan 18:18 GMT, stop
>=88%); end figure to be measured by parent.
