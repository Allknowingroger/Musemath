# oeis-a100351.R1.H1.R2.H2 — subcases (explicitly non-progress)

Stated H2: the set of bases `base` such that
every `shift > 0` with `2 ^ shift < base` has
`base - 2 ^ shift` prime is finite.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch c, taken on its dealt lease).
Honestly non-progress subcases:

* members of the set up to `5000` lie in
  `{0, 1, 2, 4, 7, 15, 21, 45, 75, 105}`,
  by a 5001-entry certificate table over
  `base = 0..5000` in twenty-one chunks of at
  most 250, kernel-checked validity and
  coverage (non-exception entries give a shift
  whose difference is `1` or has a proper
  divisor; no primality test needed);
* criterion: a bad shift excludes a base;
* necessary conditions: a member `base ≥ 3`
  has `base - 2` prime, and `base > 4` has
  `base - 4` prime.

Members above `5000` and full H2 (finiteness)
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (36s, checker-output-103.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_mem/h2_subcase,
[propext] criterion, [propext] table1_check,
none table1_cov.
Compile: first run kernel deep-recursion in
coverage concatenation, fixed by raising
maxRecDepth on mem_table, no statement change;
final 36s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 291 behind 290.
