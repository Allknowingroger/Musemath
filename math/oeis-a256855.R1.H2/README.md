# oeis-a256855.R1.H2 — subcases (explicitly non-progress)

Stated H2: every natural `n` equals
`x(3x-1)/2 + y(3y-1) + z(3z+1)/2` for naturals
`x, y` and an integer `z` (integer division, exact
in each term). Bounded audit found no elementary
full proof (pentagonal-number representation).
Chosen under the user's 2026-12-23 easy-problem
steer (cheapest tractable, modest scope).
Honestly non-progress subcases:

* the conclusion for every `n ≤ 5000`, by a
  5001-entry certificate table `(n, x, y, z+57)`
  in twenty-one chunks of at most 250,
  kernel-checked validity and coverage
  (`x ≤ 57`, `y ≤ 8`, `-57 ≤ z ≤ 57`);
* criteria: `n` pentagonal in the `x` form, in
  the `z` form, or of the form `y(3y-1)`;
* necessary conditions: each term nonnegative
  and at most `n`.

`n > 5000` outside the criteria and the full H2
are untouched. Definitions are standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (27s, checker-output-62.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `maxHeartbeats` raised and
`decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_x, criterion_y,
criterion_z, necessary_of_witness and H2_subcase;
none for table1_check and table1_cov. First
compile design (500-entry chunks, signed table
entries) hit elaboration heartbeat timeouts;
redesigned to 250-entry chunks with `z` stored
offset by 57, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 250 behind 249.
