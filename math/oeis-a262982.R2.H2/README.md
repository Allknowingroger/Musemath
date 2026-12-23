# oeis-a262982.R2.H2 — subcases (explicitly non-progress)

Stated H2: for every `n > 1000000`, there are
even `x` and `0 < y` with
`x ^ 4 + y * Nat.totient y < n` and
`IsSquare (8 * (n - (x ^ 4 + y * Nat.totient y)) + 1)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch b,
taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `1000000 < n ≤ 1005000`,
  by a 5000-entry certificate table
  `(n, x, y, s, fac)` in twenty chunks of 250,
  kernel-checked validity and coverage; `fac`
  is the prime factorisation of `y` (primes by
  own trial-division test, soundness proved),
  from which `Nat.totient y` is computed by
  `Nat.totient_mul` and `Nat.totient_prime_pow`,
  and `s ^ 2 = 8 * (n - (x ^ 4 + y * totient y)) + 1`;
* criterion: any such `x, y, s` give the
  conclusion;
* necessary bounds for any witness.

`n > 1005000` outside the criterion and full H2
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (48s, checker-output-109.txt
in loop workspace), no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion/necessary_of_witness/
h2_subcase, [propext] table1_check, none
table1_cov.
Compile: a direct kernel-`Nat.totient` table
design was probed first (250-entry chunk 56s,
and an `s = 1` witness violating strictness was
found and excluded by searching `s ≥ 3`), then
replaced by factorisation certificates; proof-
script errors only thereafter (nodup form,
IsSquare `r * r` form, `prime_dvd_prime_iff_eq`
form), fixed, no statement change; final 48s.
Trial-division machinery adapted from own
earlier entry OeisA109908.conjecture.R1.H3,
disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 9). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 297 behind 296.
