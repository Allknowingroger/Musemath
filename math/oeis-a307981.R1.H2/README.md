# oeis-a307981.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 200 < n →
  ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 +
    w * (w + 1) * (w + 2) / 6 = n
(natural division; the tetrahedral term is exact).

`A307981Subcase.lean` proves honestly **non-progress**
subcases: (1) three infinite structural families of
`n > 200` for which the conclusion holds
(`n = (t+6)^3`, `n = 2*(t+5)^3 + 1`,
`n = 3*(t+5)^3 + 2`); (2) the conclusion for every
`200 < n ≤ 20000`. `n > 20000` outside the families
and the full H2 are untouched. Definitions are
standard; no custom definitions besides H2 itself.

Proof outline for (2): a 19800-entry witness table
`(n, x, y, z, w)` over `n` in `[201, 20000]`, in ten
chunks of 1980, kernel-checked for entry validity
plus interval coverage. A bounded audit found no
elementary full proof.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~2m21s;
checker-output-32.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] family_one,
[propext, Quot.sound] family_two/three, finite_range
and H2_subcase, [propext] table check, none coverage.
`maxRecDepth` raised for the kernel `decide` checks,
disclosed in the file; one unused-variable linter
warning. One Lean file, no claim.json. Crowding
unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix cb9220d5, PLAN note
#2809028); handoffs/reviews not read or used;
independent work. Nothing submitted upstream (no fork
blocker) — this verified subcase is queued as
Musemath entry 220 behind entries 203–219, whose
GitHub approval cards expired; it must not be claimed
posted until its push is read back verified.

Scouting disclosure: eight fresh sequential step-deal
batches a–h (16 deals each, statement lines only,
programmatically filtered; JSONDecodeError deals
b1, c3, e4, f6, f7, f10, h10; lease IDs saved to
leases32.log immediately on each deal; oeis-a092938
not re-leased; no proof/PR/reduction/handoff bodies
read). Stored candidate OeisA109908.conjecture.R1.H2
assessed: minimal witness j grows and primality
certificates are heavy, not taken. Finite candidate
oeis-a316141.R1.H2.R1.H1 (300 < n ≤ 450) skipped:
its `lucas` definition is not in the dealt lines, so
the definition is opaque. First compile attempt
failed on proof-script errors only (nlinarith family
bounds); fixed with no statement change.
