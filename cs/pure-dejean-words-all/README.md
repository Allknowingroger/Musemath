# pure-dejean-words-all — subcases (entry 438, non-progress)

Stated problem (CS, Lean-check): a cleaner form of Dejean's
theorem.  The extracted statement was a placeholder skeleton
(withheld), so the Lean file uses its own explicit definitions
(`HasPeriodAt`, `Avoids`): a word of length `n` avoids exponent
above `a / b` when every factor of length `l` with a period
`p > 0` satisfies `b * l ≤ a * p`.  Dejean thresholds: `2` for
two letters, `7 / 4` for three, `7 / 5` for four, `k / (k - 1)`
for `k ≥ 5`.  Not claimed as a proof of the posed target under
upstream definitions; the general theorem is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (words, languages, verification, type, complexity,
strings, learning, optimization; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs43.log); 41 scout releases ok=True (batches d/f
`nothing_matches` twice, several `held_elsewhere` deals with no
lease, two JSONDecodeError deals in batch e with no lease
saved), othersWorking 0, crowding unverified.  Structural
candidates included conjunctive complement closure, Cardoso
subset bound, Adian monoid termination, erasing pattern
languages, positivity order 6, Knuth MOD3 circuit size,
decision-tree vs block sensitivity, Condorcet dimension and
ReLU width, all open research, analysed and released with no
claim; dead ends incl. little-shift-equivalence avoided.
Chosen pure-dejean-words-all by explicit lease.

Search (side probes, not formalised except the explicit
examples): randomised greedy extension got stuck at lengths 67
(binary, exponent at most 2), 183 (ternary, 7/4) and 84
(quaternary, 7/5) over 500 restarts, while randomised
backtracking reached length 500 in all three cases (1042, 1965
and 1245 nodes); 5- and 6-letter greedy reached length 500 at
exponents 5/4 and 6/5.  Canonical counts: ternary 7/4 to
length 18 end `..., 113, 148, 190`; quaternary 7/5 to length
16 end `..., 25, 27, 29`.  Below threshold the search trees are
finite: exhaustive canonical DFS gives maximum lengths 3
(binary, 7/4), 37 (ternary, 5/3) and 114 (quaternary, 4/3).
One earlier combined search run timed out at 280 seconds with
buffered output lost and was rerun in smaller pieces; its
results are not used.  No morphism or general construction was
found, so no cleaner form is claimed.  No handoffs/reviews/
proof bodies were read or used, nothing inadvertently seen.

Proved Lean subcases, explicitly non-progress
(`DejeanSubcases.lean`):
* `avoids_of_le_left`: monotonicity in the exponent bound;
* `avoids_prefix`, `avoids_shift`: prefixes and factors of
  avoiding words avoid;
* `hasPeriodAt_add`, `hasPeriodAt_mul`: periods add and
  multiply;
* `ne_of_adjacent`: below exponent 2, no equal adjacent
  letters;
* `length_lt_two_mul_period`: below exponent 2, every periodic
  factor has length `< 2 * p`;
* `avoids_of_bounded`: bounded decidable form of `Avoids`;
* `not_avoids_binary_four`: no binary word of length 4 avoids
  exponent above 7/4;
* `avoids_binary_three`: length 3 is attainable (sharp);
* `example_ternary`, `example_quaternary`: explicit length-21
  words avoiding exponent above 7/4 and 7/5 (`decide +kernel`
  disclosed);
* `main_subcase`: combined form.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs43.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms: none for
`avoids_of_le_left`/`avoids_prefix`, [propext, Quot.sound] for
`avoids_shift`/`hasPeriodAt_add`/`hasPeriodAt_mul`/
`avoids_of_bounded`, [propext, Classical.choice, Quot.sound]
for the other seven printed theorems.  Early runs had
proof-script errors only (argument order, interval bounds,
mul_lt form, decidability of the bounded form — fixed via
`Fin`-bounded quantification), and a length-36 `decide +kernel`
example was OOM-killed and cut to length 21; those runs'
sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  Nothing submitted
upstream (no fork); Musemath entry 438 QUEUED behind 437.
Skip pure-dejean-words-all as a fresh attempt without a
morphism/construction method for a cleaner Dejean form.
