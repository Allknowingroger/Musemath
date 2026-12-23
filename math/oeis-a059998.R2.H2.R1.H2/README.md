# oeis-a059998.R2.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: `18155 < n` (and `5 < n`) implies
there exist primes `p q r` with `p + q + r = n`
(ternary Goldbach form). Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `18155 < n ≤ 25000`, by a
  6845-entry witness table `(n, p, q)`
  (`r = n - p - q`) in twenty-eight chunks of at
  most 250, kernel-checked validity and coverage;
  every witness `p ∈ {2, 3}`, `q ≤ 163`;
  primality by own trial-division test (primes
  `≤ 163`, soundness proved);
* criteria `n - 5`, `n - 7`, `n - 10`, `n - 12`
  prime; families `n = r + 5`, `r + 7`, `r + 10`
  with `r` prime;
* necessary: `6 ≤ n`, each prime `≤ n - 4`, even
  `n > 6` forces a prime equal to `2`.

`n > 25000` outside criteria/families and full H2
untouched. Definitions standard. Trial-division
machinery adapted from my own earlier entry
oeis-a059965.R1.H2.R1.H2.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (3m19s, checker-output-74.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`, `maxRecDepth`
raised and `decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_five/family_five/
necessary_of_witness/H2_subcase, none
table1_check/table1_cov. Compile: first run
failed only on the trial-division bound
(158² ≤ 25000, prime list extended to 163),
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 8). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 262 behind 261.
