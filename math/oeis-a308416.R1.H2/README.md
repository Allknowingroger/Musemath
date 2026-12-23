# oeis-a308416.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `m` with `m % 4 = 3`, there
is a prime `p` with `IsSquare (2 * p + m)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `m ≤ 10000` with
  `m % 4 = 3`, by a 10001-entry witness table
  `(m, s)` over `m = 0..10000` in forty-one
  chunks of at most 250, kernel-checked validity
  and coverage (other residues are dummies;
  `p = (s ^ 2 - m) / 2`, `s ≤ 183`); primality
  by an own trial-division test (divisors
  `2..200`, soundness proved);
* infinite family `m = s ^ 2 - 6` for odd
  `s ≥ 3` (so `m % 4 = 3`), via `p = 3`;
* necessary conditions: any witness square
  root is odd and its square exceeds `m`.

`m > 10000` outside the family and the full H2
are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (45s, checker-output-92.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/family/necessary_of_witness/
h2_subcase, [propext] table1_check, none
table1_cov. Compile: first runs proof-script
errors only (family/necessary omega forms),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 280 behind 279.
