# oeis-a228430.R1.H2 — subcases (explicitly non-progress)

Stated H2: both
`(∀ n, 300 < n → ∃ x y, 0 < x ∧ 0 < y ∧
  x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime)`
and the same with `x ^ 3`.
Bounded audit found no elementary full
proof. User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer. This candidate was released and
eight scout batches searched for a
genuinely tractable full, disproof or
structural target; the structural
candidate oeis-a105402.R1.H2.R2.H1 was
held and analysed with no elementary
full proof found, and disproof searches
on other candidates found no
counterexample. This is therefore an
honestly labelled non-progress fallback,
re-leased explicitly by identifier.
Honestly non-progress subcases:

* both conjuncts for every `300 < n ≤ 2300`,
  by a 2000-entry certificate table
  `(n, x4, a4, fac4, x3, a3, fac3)` in eight
  chunks of 250, kernel-checked validity
  and coverage: separate witnesses for the
  two conjuncts, each value certified
  prime by a Lucas witness with prime
  factors of `v - 1` all `≤ 20000`, checked
  by own binary modular exponentiation and
  own trial-division primality (soundness
  proved), soundness via Mathlib
  `lucas_primality`;
* criterion: any such witnesses with both
  values prime give both conclusions;
* necessary bounds for any witness.

`n > 2300` outside the criterion and the
full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (3m27s,
checker-output-121.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, one
linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/
h2_subcase, [propext, Quot.sound]
criterion, [propext] table1_check, none
table1_cov. Compile: first run
proof-script error only (machinery slice
overran into the source entry's own
Entry/entryOk declarations), fixed, no
statement change. Machinery adapted from
own earlier entry
OeisA109908.conjecture.R1.H3, disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 309 behind 308.
