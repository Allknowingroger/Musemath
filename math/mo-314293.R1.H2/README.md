# mo-314293.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ m : ℕ, 2543 < m → m % 8 = 7 →
  (∀ d : ℕ, d ∣ m → d % 8 = 1 ∨ d % 8 = 7) →
  ∃ x y z : ℕ, (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 = 2 * m

`Mo314293Subcase.lean` proves honestly **non-progress**
subcases: (1) three infinite structural families of
values `m > 2543` with `m % 8 = 7` for which the
conclusion holds, with explicit witnesses
`(8 * t + 2, 1, 0)`, `(8 * t + 5, 1, 0)` and
`(8 * t + 6, 3, 0)` for `t ≥ 6`; (2) the conclusion for
`2543 < m ≤ 20000`, `m % 8 = 7`, satisfying the divisor
hypothesis, by a 2182-entry certificate table in ten
chunks (774 conclusion witnesses and 1408 entries
exhibiting a divisor violating the hypothesis),
kernel-checked for validity and coverage. Values
`m > 20000` outside the three families, and hence the
full H2, are untouched. Definitions are standard; no
custom definitions besides H2 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~19s;
checker-output-35.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for the three
families, [propext, Quot.sound] for `finite_range` and
`H2_subcase`, [propext] for the table check, none for
coverage. `maxRecDepth` raised for the table `decide`
checks, disclosed in the file. One Lean file, no
claim.json. Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, lease prefix
9d790933, PLAN note #2811438, result note #2811510,
working lease released ok=True); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 223 behind entries 203–222,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: six fresh sequential step-deal
batches a–f (cap set before scouting; 16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals a11, d4; lease IDs saved to
leases35.log immediately on each deal; scout releases
ok=True except d3, whose release returned ok=None on
both attempts and remains unverified; oeis-a092938 not
re-leased; no proof/PR/reduction/handoff bodies read).
Assessed not taken: oeis-a224363.R1.H2 (Legendre-type
prime between consecutive squares, finite-range subcase
possible), oeis-a343897.R1.H2 (witness search covered
only 1188 of 19750 values to 20000),
arxiv-2602.08286.R1.H2, oeis-a268597.R1.H2,
PollocksConjecture.pollock_tetrahedral.R2.H2
(`tetrahedral` definition not in dealt lines, opaque),
and other unbounded or definition-opaque candidates.
Compile: first attempt failed because `lake` was not on
PATH (no Lean run); second run proof-script errors only
(omega on the nonlinear family congruence goals, fixed
by explicit expansions), no statement change.
