# oeis-a271644.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ n : ℕ, 600 < n → n % 2 = 1 →
  ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2 * u ^ 2 + v ^ 2) ∨
    (∃ u v : ℕ, 0 < u ∧ n = u ^ 2 + 5 * v ^ 2)) →
  ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
    IsSquare (w * x + 2 * x * y + 2 * y * z)

`A271644Subcase.lean` proves honestly **non-progress**
subcases: (1) three infinite structural families of odd
`n > 600` for which the conclusion holds
(`n = (2t+25)^2 + 2`, `n = (2t)^2 + 17` for `t ≥ 13`,
`n = (2t+25)^2 + 18`); (2) the conclusion for every odd
`600 < n ≤ 20000` satisfying the hypothesis. Odd
`n > 20000` outside the families and the full H1 are
untouched. Definitions are standard; no custom
definitions besides H1 itself.

Proof outline for (2): a 9700-entry certificate table
`(n, tag, a, b, c, d, s)` over the odd `n` in
`[601, 19999]`, in ten chunks, kernel-checked for entry
validity plus interval coverage. Tag 0 entries (2740)
exhibit `n = 2a^2 + b^2`, `0 < a`; tag 1 entries (1182)
exhibit `n = a^2 + 5b^2`, `0 < a` — for those `n` the
hypothesis fails. The remaining 5778 entries exhibit a
conclusion witness `w = a`, `x = b`, `y = c`, `z = d`
with `a*b + 2*b*c + 2*c*d = s^2`. A bounded audit found
no elementary full proof.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~1m54s;
checker-output-31.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only [propext, Classical.choice, Quot.sound]
for the headline theorems, [propext] for the table
check, none for coverage. `maxRecDepth` raised for the
kernel `decide` checks, disclosed in the file; one
unused-variable linter warning. One Lean file, no
claim.json. Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, lease prefix
43dd2935, PLAN note #2808159); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 219 behind entries 203–218,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: stored candidate oeis-a271644
(dealt in iteration 30) reused after eight fresh
sequential step-deal batches a–h (16 deals each,
statement lines only, programmatically filtered; one
JSONDecodeError deal h15; all scout releases ok=True;
lease IDs saved to leases31.log immediately on each
deal; oeis-a092938 not re-leased; no proof/PR/
reduction/handoff bodies read). Assessed hard/research/
definition-opaque: most fresh deals, including
oeis-a109799.R1.H2 (Mersenne/Wagstaff prime bound;
small-factor certificates fail for many exponents,
e.g. p=199), wpc-prouhet-tarry-escott.R1.H2.R1.H1
(finite existential, no small construction found;
six-absolute-value form needs total multiplicity at
least 429), and mo-490792.R2.H2. An earlier compile
attempt failed on proof-script errors only (mod-2
family goals, if-reduction in the checker soundness
lemma, IsSquare unfolding); fixed with no statement
change.
