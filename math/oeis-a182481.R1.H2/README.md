# oeis-a182481.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `0 < n` with `1000 < n`,
there is `k > 0` with `6 * k * n - 1` and
`6 * k * n + 1` both prime
(twin-prime-type).
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
mo-388795 residue conditions avoid the small
factors 3, 5, 17, 19, 23 of
`(x^2 - x + 4) / 2` for every listed shift,
so no covering proof; OeisA1157 sigma
divisibility step, no small parameters
satisfy its hypotheses and the algebra
gives no contradiction; Erdos463 needs a
rough composite in a short interval;
OeisA210186 primorial count holds for
`14 <= n <= 30` with no general proof;
mo-393993 factorial leading digits are
equidistribution-strength; the rest
definition-opaque or research-level) found
no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `1000 < n <= 3000`,
  by a 2000-entry certificate table
  `(n, k, cert1, cert2)` in eight chunks of
  250, kernel-checked validity and coverage;
  Pratt/Lucas primality certificates, leaves
  `<= 20000` by own trial division,
  soundness proved, own powmod, Mathlib
  `lucas_primality`;
* criterion: any such `k` gives the
  conclusion;
* necessary conditions: any witness has
  `(6 * k * n - 1) % 6 = 5` and
  `(6 * k * n + 1) % 6 = 1`.

`n > 3000` outside the criterion and the full
H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (113s,
checker-output-131.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, two linter
warnings. Axioms: finite_range/h2_subcase
[propext, Classical.choice, Quot.sound],
necessary_of_witness [propext, Quot.sound],
criterion/table1_check [propext],
table1_cov none.
Compile: a first trial-division-only design
was abandoned after exceeding four minutes
without finishing; Pratt design first run
proof-script error only (necessary-conditions
omega), fixed, no statement change;
final 113s.
Machinery adapted from own entry
oeis-a228431.R1.H2 (entry 316), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 319 behind 318.
