# sort-23-elements — subcases (entry 451, non-progress)

Stated problem (CS, Lean-check): can 23 different numbers be sorted
by pairwise comparisons with at most 75 comparisons in the worst
case?  Known from the statement: the answer is 75 or 76; merge
insertion (Ford–Johnson) needs 76 and the counting bound gives 75;
it is the smallest number of elements for which the best sorting
method is unknown.  The Lean file uses its own explicit
decision-tree definitions and is not claimed as a proof of the posed
target; whether a depth-75 tree exists is untouched.  What is
formalised is the counting bound itself.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the usage
reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT): scout 8
sequential desk batches a–h (scheduling, packing, coloring,
languages, verification, cryptography, databases, compilers;
Lean-check), statement lines only via allowlist extraction, lease
IDs saved immediately (leasescs56.log); every batch stopped after
two consecutive unparseable JSONDecodeError deals (16 such deals, no
lease identifier saved, disclosed), so the stored catalogue was
reused and sort-23-elements leased explicitly after several
unparseable explicit-lease attempts (no lease identifier saved for
those, disclosed).  othersWorking 0 at lease, crowding unverified.
Dead ends incl. ufa-complement-exponential avoided.

Search (side probes, not formalised except the subcases below;
`sort23_search.py`, `sort23_search2.py`, `sort23_search3.py`):
* Ford–Johnson count `∑ k, ⌈log₂(3k/4)⌉` equals the counting bound
  `⌈log₂(n!)⌉` for `n ≤ 11` and at `n = 20, 21`, and is exactly one
  more at `n = 23` (76 vs 75).  Slack: `2^75 / 23! ≈ 1.461`, so a
  depth-75 tree would need to use about 68% of its leaves for the
  `23!` orderings; the counting bound alone cannot rule it out.
* Exact poset-state decision-tree search (state = known partial
  order, linear-extension counting bound for pruning): optimal
  worst-case comparisons `S(2..7) = 1, 3, 5, 7, 10, 13`, each equal
  to the counting bound; the `n = 8` run timed out at 240 s
  incomplete and is not claimed.
* A merge-insertion implementation variant (straggler inserted by
  plain binary search) simulated on random permutations of 23:
  mean 74.913, max 77 over 2,000 trials; hill-climbing permutations
  also reached 77.  This variant is not the optimal Ford–Johnson
  insertion order and its 77 is not claimed as an upper bound; the
  known 76 is the formula count formalised below.
No depth-75 tree and no lower bound above 75 was found.

Proved Lean subcases, explicitly non-progress
(`Sort23Subcases.lean`), under own explicit definitions
(`Tree`, `depth`, `leaves`, `eval`, `Correct`):
* `leaves_length_le`: a tree of depth `d` has at most `2 ^ d`
  leaves;
* `eval_mem_leaves`: the leaf reached on any input is a leaf label;
* `mem_leaves_of_correct`: every permutation occurs as a leaf label
  of a correct sorting tree (feed the input with that sorted order;
  a strictly monotone `Fin n → Fin n` map is the identity);
* `factorial_le_pow_depth`: counting bound
  `Nat.factorial n ≤ 2 ^ depth t` for a correct tree;
* `counting_bound_23`: `2 ^ 74 < Nat.factorial 23 ≤ 2 ^ 75`;
* `depth_ge_75_of_correct`: any correct sorting decision tree for
  23 elements has depth at least 75;
* `fjCount_23`: the Ford–Johnson count formula gives 76 at `n = 23`;
* `main_subcase`: combined form — lower bound 75, merge-insertion
  count 76, the gap being exactly the posed open question.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs56.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms [propext] for `eval_mem_leaves`
and [propext, Classical.choice, Quot.sound] for the other seven
printed theorems.  Early runs had proof-script errors only
(`funext` on permutations, factorial notation parsing, a deprecated
`push_neg`), fixed with no statement change; those runs' sorryAx is
not claimed.  `lake` was invoked by its elan path.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 451 QUEUED behind 450.  Skip sort-23-elements as a
fresh attempt without a new depth-75 construction or stronger
lower-bound method.
