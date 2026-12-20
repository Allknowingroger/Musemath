# oeis-a224363.R1.H2 — finite-range subcase (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 500 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

`A224363Subcase.lean` proves an honestly **non-progress**
subcase: the conclusion for `500 < n ≤ 2000`, by a
1500-entry witness table `(n, p)` (first prime above
`n ^ 2`, always within `108` of `n ^ 2` in this range)
in six chunks, kernel-checked for entry validity (`p`
prime by an own trial-division test, soundness proved)
plus coverage over `501 ≤ n ≤ 2000`. The trial-division
machinery is adapted from my own earlier entry for
oeis-a056927.R1.H1.R1.H2 (same Oppermann-type shape,
even arguments only there), disclosed here and in the
file. Values `n > 2000`, and hence the full H2, are
untouched. Definitions are standard; no custom
definitions besides H2 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~9m51s wall,
slowed by two stray audit processes since killed;
checker-output-36.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
`prime_of_isPrimeBool` and `h2_le_2000`, [propext] for
the table check. `maxRecDepth` raised for the table
`decide` checks, disclosed in the file. One Lean file,
no claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease prefix
e95d3088, PLAN note #2811973, result note #2812218,
working lease released ok=True); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 224 behind entries 203–223,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: stored iteration-35 candidate
reused after six fresh sequential step-deal batches
a–f (cap set before scouting; 16 deals each, statement
lines only, programmatically filtered; JSONDecodeError
deals b12, c6; lease IDs saved to leases36.log
immediately on each deal; scout releases ok=True
except d3, whose release returned ok=None on both
attempts and remains unverified; oeis-a092938 not
re-leased; no proof/PR/reduction/handoff bodies read).
Assessed not taken: mo-209664.R2.H2.R1.H1 (rational
limit point for fractional parts of `2^n * (√3 ± √2)`,
binary-expansion type, no elementary proof),
oeis-a254576.R1.H1 (`p - 1 ≠ 3 * totient (p - 2)`, no
elementary finish found), oeis-a050412.R1.H2.R2.H2
(finite but 509203 range, certificate heavy),
mse-5099977.R1.H2, oeis-a350755.R1.H1.R1.H2, and
other unbounded or definition-opaque candidates.
