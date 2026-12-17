# oeis-a235334.R1.H1 — DISPROOF of the stated step

Stated H1 (statement lines only, as dealt by the desk):
∀ u : ℕ, 1 ≤ u →
  (∀ a b : ℕ, 0 < a → 0 < b →
    a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
  (2 * u ^ 2 - 1).Prime

This is **false as stated**. Counterexample u = 1:
(2-1)*(2+1) = 3, the positive factor pairs (1,3), (3,1) have sum
4 = 2^2, so the hypothesis holds, but the conclusion is (1).Prime.
Presumably u > 1 was intended.

`A235334Disproof.lean` proves the negation of the exact stated H1,
the two obvious factor pairs ((2u^2-1, 2u^2+1) and (1, (2u^2-1)(2u^2+1)))
always have square sum for u ≥ 1, and the corrected implication
(hypothesis → (2u^2-1).Prime) for 2 ≤ u ≤ 200 by a 199-entry
certificate table: either 2u^2-1 prime by own trial division
(odd primes 3..283, proved correct for n ≤ 79999), or an explicit
factor pair of (2u^2-1)(2u^2+1) whose sum lies strictly between
consecutive squares; table and coverage verified by kernel `decide`.
Definitions `IsSquare` / `Nat.Prime` are standard; no custom
definitions besides H1 itself, so no definition ambiguity.
No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0 (~34s, see checker-output-14.txt), axioms
[propext, Classical.choice, Quot.sound] for both `not_H1` and
`corrected_range`.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); Musemath entry 202.
This is a disproof of the step as formalised, not a proof of H1.
