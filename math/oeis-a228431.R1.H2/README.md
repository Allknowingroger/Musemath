# oeis-a228431.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `764 < n` (and `1 < n`), there
are positive `x y` with `n = x + y` and
`x * (x + 1) / 2 + y * (2 * y - 1)` prime.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
oeis-a212211 prime-counting inequality,
oeis-a248369 prime-gap divisor and
oeis-a246907 sigma equation analysed,
searched and released with notes, no
elementary full proof; the rest
definition-opaque or research-level) found
no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `764 < n <= 2764`, by a
  2000-entry certificate table `(n, x, cert)`
  in eight chunks of 250, kernel-checked
  validity and coverage; `cert` is a
  Pratt/Lucas primality certificate tree for
  `x * (x + 1) / 2 + (n - x) * (2 * (n - x) - 1)`
  (leaves `<= 20000` by own trial division,
  soundness proved; internal nodes by own
  binary modular exponentiation and Mathlib
  `lucas_primality`);
* criterion: any such `x` with the value
  prime gives the conclusion;
* necessary conditions: any witness `x`
  satisfies `x < n` and the value is odd
  (when it is not `2`).

`n > 2764` outside the criterion and the full
H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (96s,
checker-output-128.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, two linter
warnings. Axioms: finite_range/h2_subcase
[propext, Classical.choice, Quot.sound],
criterion/necessary_of_witness
[propext, Quot.sound], table1_check [propext],
table1_cov none.
Compile: first run machinery-slice error only
(stray duplicated doc comment), fixed, no
statement change; final 96s.
Machinery adapted from own entry
oeis-a220419.R1.H2 (entry 315), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 316 behind 315.
