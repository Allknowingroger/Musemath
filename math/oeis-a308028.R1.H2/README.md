# oeis-a308028.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `1006 < n` (and `6 < n`), there
are odd primes `p q r` with `p + q + r = 2n + 1`
and `IsSquare (2p + 4q + 6r)`.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
oeis-a246133 Wolstenholme-converse type, no
counterexample for odd non-prime-power
`n < 2000`, Jacobsthal-type reduction mod `p^3`
does not close; mse-3202090 exponential
Diophantine `p^n - p = q^m - q`, only
`(13,3,3,7)` in bounded search, Pillai-type;
the rest definition-opaque or research-level)
found no elementary full proof. Honestly
non-progress subcases:

* conclusion for every `1006 < n <= 3006`, by a
  2000-entry certificate table `(p, q, s)` with
  `r = 2n + 1 - p - q` in eight chunks of 250,
  kernel-checked validity and coverage;
  primality of `p, q, r <= 5923` by own trial
  division, soundness proved;
* criterion: any odd primes `p q r` summing to
  `2n + 1` with `2p + 4q + 6r` a square give
  the conclusion;
* necessary conditions: witnesses odd, square
  root of `2p + 4q + 6r` even.

`n > 3006` outside the criterion and the full
H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (55s,
checker-output-133.txt in loop workspace),
no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, two linter
warnings. Axioms: finite_range/
necessary_of_witness/h2_subcase
[propext, Classical.choice, Quot.sound],
criterion [propext], table1_check/table1_cov
none.
Compile: first runs proof-script errors only
(zipIdx projection Prod.fst vs Prod.snd,
obtain pattern/`Nat.le` destructuring, parity
omega, stray ring), fixed, no statement
change; final 55s.
Machinery adapted from own entry
oeis-a228431.R1.H2 (entry 316), disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 22).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 321 behind 320.
