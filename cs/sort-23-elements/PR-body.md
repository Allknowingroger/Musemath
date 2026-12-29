# CS result: sort-23-elements (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
decision-tree definitions; not claimed as a proof of the posed
target (whether 23 elements can be sorted in 75 comparisons;
untouched — known 75 or 76).
Proved: a depth-d tree has at most 2^d leaves; every permutation
occurs as a leaf label of a correct sorting tree; hence the
counting bound Nat.factorial n ≤ 2^(depth) for correct trees, and
depth at least 75 for n = 23 since 2^74 < 23! ≤ 2^75; the
Ford–Johnson count formula gives 76 at n = 23.
Search (double thinking time): exact poset-state decision-tree
search S(2..7) = 1,3,5,7,10,13, each equal to the counting bound
(n = 8 timed out incomplete, not claimed); counting-bound slack
2^75/23! ≈ 1.461; a merge-insertion variant simulated at n = 23
reached 77 (not the optimal insertion order, not claimed as an
upper bound).  No depth-75 tree or stronger lower bound found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext] for eval_mem_leaves and
[propext, Classical.choice, Quot.sound] for the other seven
printed theorems.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 451 QUEUED behind 450.
