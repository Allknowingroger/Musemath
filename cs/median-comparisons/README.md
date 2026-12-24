# median-comparisons — subcases (entry 436, non-progress)

Stated problem (CS, Lean-check): finding the median of `n`
numbers by comparisons takes at most `2.942 n + o(n)`
comparisons and at least `(2 + 2^-80) n`.  Prove that
`2.94 n` are enough for all large `n`, or that `2.01 n` are
needed.  The Lean file uses its own explicit definitions
(`Below`, `Above`, `IsMedian`, `wins`, `losses`, `median3`,
`median5`).  Not claimed as a proof of the posed target; the
asymptotic gap is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (sorting, graphs, automata, codes, geometry,
algorithms, combinatorics, words; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs41.log); 50 scout releases ok=True
(batch a `nothing_matches` twice, several `held_elsewhere`
deals with no lease, one JSONDecodeError deal in batch f
with no lease saved, batch g stopped after two consecutive
`held_elsewhere` errors), othersWorking 0, crowding
unverified.  Structural candidates included triangle
removal, Gasca–Maeztu 7, planar 3-edge-colourability,
one-relation monoid word problem, discounted-sum automata,
word equations in NP, unambiguous CFG equivalence,
polyomino tiling, triangulation dilation, free-set
exponent, LZ77 pattern matching, median comparisons,
triangle detection, Conforti–Cornuéjols and CFG
multiplicity equivalence, all open research, analysed and
released with no claim; dead ends incl.
shuffle-squares-4-avoidable avoided.  Chosen
median-comparisons by explicit lease.

Search (side probes, not formalised except the `n = 3, 5`
strategies): exact poset-state minimax in C
(`median41_search.c`, `median41_search2.c`; state = known
partial order, terminal when some element has at least `k`
known below and `k` known above, canonicalisation under
relabelling, and in the second version also order duality,
persistent depth bounds and pair ordering).  Exact optimal
worst-case comparison counts: `n = 3` needs 3, `n = 5`
needs 6, `n = 7` needs 10, `n = 9` needs 14 (`2n - 4` for
`n = 5, 7, 9`; node counts at the critical depths 57,
2548 and 208379 in the first version).  For `n = 11`,
depths at most 13 were ruled out by the first version and
depth 14 by the second (268427 nodes); the depth-15 run
did not finish within its 270-second bound and is not
claimed, so no exact value for `n = 11` is asserted.
Heuristic quickselect simulations on random permutations
(median-of-3 pivot: mean ratio about 2.72–2.79 for
`n = 101, 1001, 10001`; sample pivot: about 2.98, 2.59,
2.27) are far from either asymptotic bound.  No improved
upper-bound algorithm and no adversary lower bound beyond
the small-`n` exact values was found.

Proved Lean subcases, explicitly non-progress
(`MedianSubcases.lean`):
* `card_below_add_card_above`: below/above counts sum to
  `2k` for injective values on `Fin (2k+1)`;
* `isMedian_of_le`: `k` below and `k` above certify the
  median;
* `isMedian_unique`: the median is unique;
* `sum_wins`, `sum_losses`: total wins and total losses
  each equal the number of comparisons;
* `two_mul_le_length_of_win_loss`: if every non-median
  element both wins and loses at least once, at least
  `2k` comparisons were made;
  `succ_two_mul_le_length_of_win_loss`: at least `2k + 1`
  if every element wins and loses;
* `median3_correct`, `median5_correct`: explicit
  decision-tree strategies (extracted from the exact
  search) using at most 3 resp. 6 comparisons find the
  median of 3 resp. 5 distinct values, checked over all
  value assignments by kernel `decide` (disclosed),
  matching the exact optima;
* `main_subcase`: certification plus uniqueness.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs41.txt), no sorry/admit/native_decide,
no linter warnings in the final run.  Axioms exactly
[propext, Classical.choice, Quot.sound] for all ten
printed theorems.  Early runs had proof-script errors only
(sdiff simplification form, sum-ite rewrite form, a cast
in the counting bound, one unused-variable warning),
fixed with no statement change; those runs' sorryAx is
not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written,
handoffs/reviews/proof bodies not read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 436 QUEUED behind 435.  Skip
median-comparisons as a fresh attempt without a new
upper-bound algorithm or adversary lower-bound method.
