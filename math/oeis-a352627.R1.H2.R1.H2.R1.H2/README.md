# oeis-a352627.R1.H2.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: `2150 < n`, `n % 4 = 2` implies some
`a b c d` with
`a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* conclusion for every `2150 < n ≤ 10000`,
  `n % 4 = 2`, by a 7850-entry certificate table
  `(n, a, b, c, d)` over `n = 2151..10000` in
  thirty-two chunks of at most 250, kernel-checked
  validity and coverage (witnesses `a ≤ 99`,
  `b ≤ 70`, `c ≤ 5`, `d ≤ 7`; dummy entries have
  `n % 4 ≠ 2`);
* infinite family `n = 4*t^2 + 6` (`24 ≤ t`);
* criteria `n = a^2 + 6` (`a` even) and
  `n = a^2 + 2*b^2`;
* necessary: `a^2, 2*b^2, c^4, 4*d^4 ≤ n`, and
  not (`a` odd and `c` even).

`n > 10000` outside family/criteria and full H2
untouched. Definitions standard.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (54s, checker-output-69.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed, one unused-variable
linter warning. Axioms [propext, Quot.sound]
finite_range/necessary_of_witness/H2_subcase,
[propext, Classical.choice, Quot.sound] family,
[propext] criterion_six/criterion_ab/table1_check,
none table1_cov. Compile: proof-script errors
only first run (by_cases name shadowing, empty
simp), fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 3). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 257 behind 256.
