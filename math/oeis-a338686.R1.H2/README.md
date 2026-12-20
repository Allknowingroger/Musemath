# oeis-a338686.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 200 < n → (0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧
  x^5 + y^2 + z^2 / 7 = n)  (natural-number division)

`A338686Subcase.lean` proves honestly **non-progress**
subcases. Definitions are standard; no custom definitions
besides H2 itself.

Bounded audit found no elementary full proof for all
`n > 200`. Proved instead:

1. Three infinite structural families
   (`A338686Subcase.family_one/two/three`): with `z = 7 * t`
   the division term is exact (`z^2 / 7 = 7 * t^2`), giving
   `n = 1 + 7 * t^2` (`x = 0, y = 1`), `n = 5 + 7 * t^2`
   (`x = 1, y = 2`) and `n = 33 + 7 * t^2` (`x = 2, y = 1`),
   each with `n > 200` for the stated bounds on `t`.
2. `A338686Subcase.finite_range` / `H2_subcase`: the
   conclusion for every `200 < n ≤ 20000`, by a 19800-entry
   witness table `(n, x, y, z)` (`x ≤ 5`, `y ≤ 141`,
   `z ≤ 374`) in ten chunks, kernel-checked for entry
   validity plus coverage of each interval
   (`table.map Prod.fst = List.range' lo 1980`).

The full H2 and `n > 20000` outside the three families are
untouched.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~3m31s; checker-output-27.txt
in the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for
the three families, [propext, Quot.sound] for
`finite_range`/`H2_subcase`, [propext] for the table check,
none for coverage. Compile disclosures: the first compile
attempt was killed by a service restart after ~2min with no
output; the retry passed cleanly. One unused-variable
linter warning in `H2_subcase`. One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix d46aea98, PLAN note #2804567,
result note #2804766); handoffs/reviews not read or used;
independent work. Nothing submitted upstream (no fork
blocker) — this verified subcase is queued as Musemath entry
215 behind entries 203–214, whose GitHub approval cards
expired; it must not be claimed posted until its push is
read back verified.

Scouting disclosure: stored candidate metadata reused first
(oeis-a056927, oeis-a338686, oeis-a092938 finite-range
subcases at best), then eight fresh step-deal batches a–h
(16 deals each, statement lines only, programmatically
filtered; JSONDecodeError deals a7, a8, a9, f8, f10; scout
releases ok=True except f4, f15 ok=None unverified; no
proof/PR/reduction/handoff bodies read). Most deals
research-level or definition-opaque; other candidates noted
include Oppermann finite-but-huge range, oeis-a376337
totient equation, oeis-a387060/oeis-a387760 twin-prime-like
steps, oeis-a303702, oeis-a213525 (all unbounded or
not elementarily full-provable on bounded audit). This
candidate was then leased by explicit identifier.
