# CS result: pcp-three-pairs (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(is three-pair Post correspondence decidable? — open).
Proved: all pairs strictly shorter on one side implies no
solution; one-pair instance `[(u, v)]` solvable iff `u = v`;
equal pair solves, enlarging/swapping preserve solutions;
first pair of a solution is prefix-comparable; over a
one-letter alphabet mixed length signs always give a
solution; explicit binary instance
`(1111111,111), (00,0000000), (0,11111)` has a length-49
solution (kernel `decide +kernel`, disclosed; minimality
from search, not formalised). Search: difference-graph BFS —
systematic 8,436 binary length≤2 instances (longest shortest
solution 5), 180,000 random instances, genetic search best
shortest solution 49 (counter-like), 20,000 marked instances
all closing within 60 states; no undecidability gadget or
decidability route found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
standard axioms. Crowding unverified, othersWorking 0,
independently written, handoffs not read or used. Nothing
submitted upstream (no fork); Musemath entry 428 QUEUED
behind 427.
