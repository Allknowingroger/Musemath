# oeis-a343460.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 300 < n → (1 < n → ∃ x y k : ℕ, ∃ z : ℤ, 0 < k ∧
  (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + z * (3 * z + 1) / 2 + 2 ^ k = (n : ℤ))

`A343460Subcase.lean` proves honestly **non-progress**
subcases only:

1. Three infinite structural families, each giving
   arbitrarily large `n > 300`: `n = 2 ^ k + 2` (`k ≥ 9`),
   `n = y ^ 3 + 9` (`y ≥ 7`), and `n = 2 ^ k + 1`
   (`k ≥ 9`).
2. The finite range `300 < n ≤ 20000`
   (theorem `A343460Subcase.H2_subcase`), by a
   19700-entry witness table `(n, x, y, k, w)` with
   `w = z + 200`, `x ≤ 3`, `y ≤ 27`, `k ≤ 14`,
   `-115 ≤ z ≤ 115`, in ten chunks, kernel-checked for
   entry validity plus interval coverage.

`n > 20000` outside the three families and the full H2
are untouched. Definitions are standard; no custom
definitions besides H2 itself. A bounded audit found no
elementary full proof.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~2m53s;
checker-output-30.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for the three
families, [propext, Quot.sound] for
`finite_range`/`H2_subcase`, [propext] for the table
check, none for coverage. `maxRecDepth` raised for the
kernel `decide` checks, disclosed in the file; one
unused-variable linter warning remains. One Lean file,
no claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease prefix
c1c2b81e, PLAN note #2807015); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 218 behind entries 203–217,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: eight fresh sequential step-deal
batches a–h (16 deals each, statement lines only,
programmatically filtered; JSONDecodeError deals a14,
a15, c15, e9, g3; offline deals c13, g5 with empty
extracted statements; scout releases ok=True except
c11 and f10 ok=None, unverified; no
proof/PR/reduction/handoff bodies read). Lease IDs were
saved to a file immediately on each deal. Assessed
hard/research/definition-opaque or infeasible: most
fresh deals, including
SierpinskiNumber.selfridge_conjecture.R1.H1 (finite
statement, but 124 odd `k < 78557` outside the six
exceptions have no witness `n < 2000` by computation,
so a full certificate table is infeasible here),
oeis-a271644.R1.H2.R1.H1 and
OeisA109908.conjecture.R1.H2 (finite-range subcases
possible, not taken). Earlier compile attempts failed
on proof-script/elaboration errors only (negative
integer literals in the certificate table timed out
elaboration, fixed by storing `w = z + 200`; a
duplicated doc comment; an `nlinarith` step).
