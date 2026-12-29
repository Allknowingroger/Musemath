# CS result: ufa-complement-exponential (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (whether
some n-state binary UFA needs 2^(c*n) states for its complement
even as an NFA; untouched).
Proved: runs split at word boundaries; a fooling set of size k
forces at least k states; the subset-construction DFA with
2^(card σ) states accepts exactly the complement and is
unambiguous; flipping acceptance of a deterministic automaton
accepts the complement with the same states.
Search (double thinking time): exact enumeration n = 2, 3 (max
complement DFA 4, 8); hill-climbing/annealing over unambiguous
NFAs reached complement DFA size 64 = 2^6 at n = 6 (fooling set
for the complement NFA only size 4), degrading at n = 8, 10;
n = 12 runs timed out incomplete and are not claimed.  No
exponential family or subexponential upper bound found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext, Classical.choice, Quot.sound] for all nine
printed theorems.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 450 QUEUED behind 449.
