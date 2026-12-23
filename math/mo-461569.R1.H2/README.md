# mo-461569.R1.H2 — subcases (explicitly non-progress)

Stated H2: `∀ n a b : ℕ, 375501 < n → b ≤ a →
n^2 ≠ 100*(10^a + 10^b) + 16`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch c,
taken on its dealt lease). Honestly
non-progress subcases:

* conclusion for every `375501 < n ≤ 380501`,
  all `b ≤ a`, by a 5000-entry table in twenty
  chunks of 250, kernel-checked validity and
  coverage; in this range equality would force
  `a ≤ 9` by size, and the table checks every
  `a ≤ 9`, `b ≤ a`;
* criterion: `n^2 % 100 ≠ 16` gives the
  conclusion for any `n, a, b`;
* necessary conditions from equality: `n` even,
  `n^2 % 100 = 16`, and
  `100 * 10^a < n^2 ≤ 200 * 10^a + 16`
  (for `b ≤ a`).

`n > 380501` outside the criterion and the
full H2 are untouched. Explicitly
non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (53s,
checker-output-115.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/necessary_of_eq/h2_subcase,
[propext, Quot.sound] criterion_mod,
[propext] table1_check, none table1_cov.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 11).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 303 behind 302.
