# de-bruijn-minimum-discrepancy — subcases (entry 440, non-progress)

Stated problem (CS, Lean-check): the discrepancy of a string over
an alphabet is the maximum, over all substrings, of (count of the
most frequent symbol minus count of the least frequent symbol).
A de Bruijn sequence of order `n` over `k` symbols is a cyclic
string of length `k^n` containing every length-`n` word exactly
once.  Its discrepancy is at least `n` (the run `a^n` occurs);
discrepancy `n` is attainable for `k = 2`, discrepancy `n + 1`
for every `k`, and it is conjectured that `n` is attainable
except for `n = 2`, `k = 3, 4`.  The Lean file uses its own
explicit definitions (`DiscLE`, `windows`, `IsDB`) and is not
claimed as a proof of the posed target; the general conjecture
is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (databases, cryptography, bioinformatics, graphics,
numerical, games, optimization, discrete; Lean-check), statement
lines only via allowlist extraction, lease IDs saved immediately
(leasescs45.log); 16 scout releases ok=True (five fields
`nothing_matches` twice each, batches b/g stopped after two
consecutive `held_elsewhere` errors, no lease for those deals),
othersWorking 0, crowding unverified.  Structural candidates
included locally decodable codes, secure two-party computation,
CCA from CPA, slow-server thresholds, price of stability,
Kesten–Stigum, ReLU minimal width (5,3), tensor PCA and LPN,
all open research/unformalized, analysed and released with no
claim; dead ends incl. s-combinator-word-problem, APN degree /
permutation and Sylver coinage 16 avoided.  Stored catalogue
reused for the chosen candidate, leased explicitly.  The
extracted statement was a placeholder skeleton, withheld.

Search (side probes, not formalised except the explicit
examples; `debruijn45.c`):
* Exact enumeration of all de Bruijn cycles (first edge fixed):
  `(k,n) = (2,4)`: 16 cycles, discrepancy histogram
  {4:8, 5:8}, minimum 4 = n.  `(2,5)`: 2048 cycles,
  {5:224, 6:688, 7:912, 8:224}, minimum 5 = n.
  `(3,2)`: 24 cycles, all discrepancy 3 = n+1.
  `(4,2)`: 20736 cycles, {3:9072, 4:11664}, minimum 3 = n+1.
  `(3,3)`: 373248 cycles, {3:300, 4:37260, 5:198984,
  6:136704}, minimum 3 = n.  These match the conjecture,
  including the two exceptional cases.
* Successor-swap annealing (triple rotations / double swaps of
  Eulerian-circuit successors, 2M iterations, 3 seeds each):
  discrepancy `n` found for binary `n = 6, 7, 8` and `(5,2)`;
  stalled at `n+1` for `(6,2), (7,2), (8,2), (4,3), (3,4)` and
  above for `(5,3), (3,5), (4,4)`.
* Discrepancy-pruned backtracking (pair-prefix-range pruning
  plus connectivity pruning) then found discrepancy-`n`
  examples where annealing had stalled: `(6,2)` discrepancy 2
  (4,469,142 nodes), `(4,3)` discrepancy 3 (673,212 nodes),
  `(3,4)` discrepancy 4 (110,955 nodes), and `(5,2)`
  discrepancy 2 (5,616 nodes).  The same search hit its node
  caps (3M–20M nodes, several seeds) without success for
  `(7,2), (8,2), (5,3), (6,3), (3,5), (4,4), (3,6), (2,9)`;
  those runs are incomplete and not claimed either way.  One
  early version of the search segfaulted from per-level stack
  buffers at larger lengths; fixed with static buffers and
  rerun, disclosed.  No general construction or lower-bound
  improvement was found.
No handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.

Proved Lean subcases, explicitly non-progress
(`DeBruijnSubcases.lean`):
* `discLE_mono`: the discrepancy bound is monotone in `D`;
* `discLE_of_length_le`: discrepancy at most the length;
* `le_of_constant_segment`: a constant segment of length `n`,
  with a second symbol available, forces discrepancy at
  least `n` (the run lower bound);
* `discLE_nil`, `discLE_singleton`;
* `example_3_2`, `example_4_2`: explicit de Bruijn sequences
  of discrepancy `3 = n + 1` (the conjectured exceptions),
  `decide +kernel` disclosed;
* `example_5_2`: explicit de Bruijn sequence of discrepancy
  `2 = n`; `example_3_3`: discrepancy `3 = n`;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs45.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms [propext, Quot.sound]
for `discLE_mono`/`discLE_of_length_le`/`main_subcase`,
[propext, Classical.choice, Quot.sound] for
`le_of_constant_segment`, [propext] for the four examples.
Early runs had proof-script errors only (a `count_le_length`
application, missing `Fin` annotations on the explicit lists,
and missing `Decidable` instances for the definitions); those
runs' sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  Nothing submitted
upstream (no fork); Musemath entry 440 QUEUED behind 439.
Skip de-bruijn-minimum-discrepancy as a fresh attempt without
a general discrepancy-`n` construction method.
