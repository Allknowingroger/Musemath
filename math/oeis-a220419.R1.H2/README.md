# oeis-a220419.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `527 < n` and `557 < n`, there
are positive `x y` with `x + y = n` and
`2*x+1`, `2*y-1`, `x^3+2*y^3` all prime.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches; the
Sierpinski existential candidate's t=0 value
79309*2^38+1 is composite
23*1396757*678599627 with no elementary
witness, released with note; the rest
definition-opaque or research-level) found
no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `557 < n <= 2557`, by a
  2000-entry certificate table `(n, x, cert)`
  in eight chunks of 250, kernel-checked
  validity and coverage; `cert` is a
  Pratt/Lucas primality certificate tree for
  `x^3+2*(n-x)^3` (leaves `<= 20000` by own
  trial division, soundness proved; internal
  nodes by own binary modular exponentiation
  and Mathlib `lucas_primality`), and
  `2*x+1`, `2*(n-x)-1` by the same trial
  division;
* criterion: any such `x` with the three
  values prime gives the conclusion;
* necessary conditions: any witness `x` is
  odd and `x < n`.

`n > 2557` outside the criterion and the full
H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (190s,
checker-output-127.txt in loop workspace;
representative first chunk probed first,
30s), no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, one linter
warning. Axioms as printed in
checker-output-127.txt (standard only).
Compile: first probe runs proof-script errors
only (missing LucasPrimality import, stray
doc comment from machinery slice, entry
destructuring, necessary-lemma arithmetic), fixed, no statement change.
Machinery adapted from own earlier entry
oeis-a053001.R2.H1 (entry 312), trial range
extended to leaves up to 20000, disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 315 behind 314.
