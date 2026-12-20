# oeis-a300708.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
for `300 < n`, there exist `x y z w : ℕ` with `z ≤ w`,
`n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2`,
`IsSquare x ∨ IsSquare y`, and
`IsSquare ((x : ℤ) - y)` (so `y ≤ x` and `x - y` is a
square).

`A300708Subcase.lean` proves honestly **non-progress**
subcases:

* three infinite families: `n = 481 + 2 * t ^ 2`
  (`x = 16`, `y = 15`, `z = w = t`),
  `n = 545 + 2 * t ^ 2` (`x = 17`, `y = 16`,
  `z = w = t`), and `n = 2320 + t ^ 2` (`x = 36`,
  `y = 32`, `z = 0`, `w = t`);
* the conclusion for `300 < n ≤ 10000`, by a
  9700-entry witness table in ten chunks, kernel-checked
  entry validity and coverage. Squareness is certified
  by explicit roots in each entry
  `(n, x, y, z, w, a, b)` with `a ^ 2 = x` or
  `a ^ 2 = y`, and `b ^ 2 = x - y`.

`n > 10000` outside the families and the full H2 are
untouched. Definitions are standard; no custom
definitions besides H2 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~80s;
checker-output-38.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Quot.sound] for the families, finite_range
and H2_subcase, [propext] for table1_check, none for
table1_cov. `maxRecDepth` raised for the table
`decide` checks, disclosed in the file; one
unused-variable linter warning. One Lean file, no
claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease
prefix 24877af1, PLAN note #2813447, result note
attempt returned ok=None with no id — unverified,
not retried; working lease released ok=True); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 226 behind entries 203–225,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: stored iteration-37 candidate
reused after two fresh sequential step-deal batches
a–b (cap ~4 set before scouting; 16 deals each,
statement lines only, programmatically filtered; no
JSONDecodeError deals; lease IDs saved to
leases38.log immediately on each deal; all scout
releases ok=True; oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read). Assessed not
taken: the batch a–b candidates (open/research-level
or definition-opaque, e.g. Bateman–Horn, Andrica,
sausage conjecture, Lovász, Erdős variants) and other
unbounded candidates. Compile disclosures: first
attempt used `Nat.sqrt` in the kernel checker and was
killed after ~2 minutes with no output, replaced by
explicit root certificates; then proof-script errors
only (`IsSquare` is `∃ r, x = r * r`, tuple projections
needed `dsimp only`), no statement change.
