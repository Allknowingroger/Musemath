# oeis-a350088.R1.H3 — subcases (explicitly non-progress)

Stated H3: for `c = 7` or `c = 11`, every
`n > 128` with `n % 16 ≠ 0` and `¬ IsSquare n`
has a representation
`n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4`
with `0 < t` and `(t + w + z) % 2 = n % 2`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `128 < n ≤ 5000`, both
  values of `c`, by a 9744-entry witness table
  `(c, n, t, w, x, y, z)` in thirty-nine chunks
  of at most 250, kernel-checked validity and
  coverage (dummy entries `t = 0` certify
  `n % 16 = 0` or `n = w ^ 2`);
* families `n = t ^ 2 + 7` (`c = 7`) and
  `n = t ^ 2 + 11` (`c = 11`), `t` positive;
* necessary bounds: each summand at most `n`.

`n > 5000` outside the families and full H3
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m52s, checker-output-88.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed; no warnings. Axioms
[propext, Quot.sound] finite_range/family_seven/
H3_subcase, [propext, Classical.choice, Quot.sound]
necessary_of_witness, [propext] table1_check,
none table1_cov. Compile: first runs proof-script
errors only (coverage arithmetic needed explicit
range bounds in the validity checker; parity
step), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 9). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 276 behind 275.
