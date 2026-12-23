# SternPrime.isSternPrime_iff.R1.H1.R2.H2 — subcases (explicitly non-progress)

Stated H2: prime `q`, `1493 < q`, `q % 3 = 2`,
`q` not `3 + 2*b^2` and not `5 + 2*b^2` (`b > 0`)
implies some `b > 0` with `(18*b^2) % 5 ≠ q % 5`
and `q - 18*b^2` prime. Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every prime `1493 < q ≤ 5000`,
  `q % 3 = 2` (excluded-form hypotheses not
  needed), by a 3507-entry certificate table
  `(q, b, d)` over `q = 1494..5000` in fifteen
  chunks of at most 250, kernel-checked validity
  and coverage; witness `b ≤ 12`, primality by own
  trial division (divisors `2..100`, soundness
  proved), dummy entries certify `q % 3 ≠ 2` or a
  proper divisor;
* criteria `b = 1` (`q - 18` prime, `q % 5 ≠ 3`)
  and `b = 2` (`q - 72` prime, `q % 5 ≠ 2`);
* necessary: `18*b^2 < q`,
  `(q - 18*b^2) % 3 = 2`.

`q > 5000` outside criteria and full H2 untouched.
Definitions standard (`Nat.Prime`).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (20s, checker-output-68.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed, one unused-variable
linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_one/criterion_two/H2_subcase,
[propext, Quot.sound] necessary_of_witness,
[propext] table1_check, none table1_cov.
Compile: proof-script errors only first run,
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 17). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 256 behind 255.
