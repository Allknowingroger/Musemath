# oeis-a291635.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `4095 < n`, `¬ 4 ∣ n`, if no
four-squares representation of `n` has
`x + 2*y + 5*z` in `[7, 13, 19, 43, 103, 229, 349]`,
then some representation has `s = x + 2*y + 5*z`
with `s`, `s - 2`, `s + 4`, `s + 10` all prime.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `4095 < n ≤ 9095` with
  `¬ 4 ∣ n`, unconditionally (the list
  hypothesis is not needed in this range), by
  a 5000-entry witness table (dummy entries
  for `4 ∣ n`; witness `s` in the listed set,
  each listed value giving a prime quadruple)
  in twenty chunks of 250, kernel-checked
  validity and coverage;
* list criterion: a representation with
  `x + 2*y + 5*z` in the listed set gives the
  conclusion;
* necessary bounds: each square at most `n`.

`n > 9095` outside the criterion and full H2
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (36s, checker-output-105.txt
in loop workspace; representative first chunk
probed first, 6s), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion_list/necessary_of_witness/
h2_subcase, [propext, Quot.sound] table1_check,
none table1_cov.
Compile: first full run proof-script errors only
(list-membership simp form, omega implicit
witness), fixed, no statement change; final 36s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 293 behind 292.
