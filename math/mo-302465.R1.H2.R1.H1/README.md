# mo-302465.R1.H2.R1.H1 — subcases (entry 399, non-progress)

Stated step: for every `b ≠ 0`, `b ≠ 40`,
there exist integers `w y z` with
`128 * b + 97 = w^2 + 32 * y^2 + 32 * z^2`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases211.log; 64 scout releases ok=True,
working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- oeis-a387907.R1.H2 (batch a) — odd digit in
  2^n for listed residues mod 500: no
  counterexample n<5000 searched, no elementary
  digit argument.
- oeis-a266153.R1.H2 (batch b) — y^3=x^4+z^2+n:
  representations sparse, 353 of n in
  1001..3000 without witness y<60 searched,
  no construction.
- oeis-a082871.R1.H1 (batch c) — 1+y! square
  only y=4,5,7: holds y<30 searched, Brocard-type
  resistance.
- oeis-a258802.R1.H2 (batch e) — prime form
  p=c+b*d: holds for all 319 cases p<10000
  searched, no elementary construction.
- oeis-a279756.R1.H2 (batch e) — prime
  p≡2 mod q, q≤p<q^2: witnesses for prime
  20000<q≤22000 searched (max multiplier 55),
  Linnik-type in general.
- chosen target itself (batch h) — ternary form
  holds for all b<2000, b≠40 searched (and
  fails at b=40), but no elementary proof;
  ternary quadratic form theory needed.
Rest definition-opaque or research/open.

Result — explicitly non-progress
(`Mo302465H1Subcases.lean`):
- conclusion for `1 ≤ b ≤ 2000`, `b ≠ 40`, by a
  1999-entry witness table `(b, w, y, z)` in
  eight chunks of at most 250, kernel-checked
  validity and coverage, max `w = 497`;
- criterion: `128 * b + 97` a square (y=z=0);
- necessary bounds on any witness.
`b > 2000` outside the criterion and the full
statement are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(35s final, `checker-output-211.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel
disclosed, no linter warnings in final run.
Axioms exactly [propext, Quot.sound]
finite_range/h1_subcase, [propext]
criterion/table1_check, [propext,
Classical.choice, Quot.sound]
necessary_of_witness, none table1_cov.
Compile: early runs proof-script errors only
(rewrite direction, interval_cases bound,
range' membership form, implicit offset),
fixed, no statement change; those runs'
sorryAx not claimed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 15. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
022dc3df, PLAN #3072797, result #3073038,
working lease released ok=True. Entry 399
QUEUED behind 398, not posted. Usage ~75% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
