# oeis-a234504.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `140 < n` (and `10 < n`), there
are positive `k m` and `e` with `k + m = n`,
`4 * Nat.totient k + Nat.totient m = 4 * e` and
`(2 ^ e - 5).Prime`.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
OeisA109905 covering construction,
oeis-a068869 factorial-square and
oeis-a338472 Giuga-type analysed, searched and
released with notes, no elementary full proof;
the rest definition-opaque or research-level)
found no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `140 < n <= 340`, by a
  200-entry certificate table
  `(n, k, m, e, fac k, fac m)` (one chunk of
  200), kernel-checked validity and coverage;
  totient values via factorisation certificates
  (own `phiFac` product formula proved, prime
  factors by own trial division, soundness
  proved); primality of `2 ^ e - 5` for the
  exponents `e <= 66` in the certificate list
  by Pratt/Lucas certificate trees (leaves
  `<= 20000` by own trial division; internal
  nodes by own binary modular exponentiation
  and Mathlib `lucas_primality`);
* criterion: any such `k m e` with `2 ^ e - 5`
  prime gives the conclusion;
* necessary condition: any witness satisfies
  `4 ∣ Nat.totient m`.

`n > 340` outside the criterion and the full
H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (14s,
checker-output-129.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, one linter
warning. Axioms: finite_range/criterion/
necessary_of_witness/h2_subcase/prime_of_e
[propext, Classical.choice, Quot.sound],
table1_check [propext, Quot.sound],
table1_cov none.
Compile: first designs timed out in kernel
`decide` on `Nat.totient` directly and in
`norm_num` primality on `2 ^ 66 - 5`; replaced
by factorisation certificates and Pratt/Lucas
certificates respectively, proof-script errors
only thereafter, no statement change; final
14s.
Machinery adapted from own entries
oeis-a228431.R1.H2 (entry 316, Pratt/Lucas)
and oeis-a067843.R1.H1 (totient factorisation),
disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 317 behind 316.
