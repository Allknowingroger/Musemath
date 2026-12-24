# CS result: e-lions-grid (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(do n − 1 lions clear the n × n grid for large n, open).
Proved: the row sweep with n lions clears the grid after
n − 1 rounds, formalising the known upper bound L(n) ≤ n.
Exact BFS found 2 lions clear 3 × 3 and 3 lions clear 4 × 4,
while 2 lions cannot clear 4 × 4; heuristic search found
n − 1-lion schedules for n = 5, 6, 7.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
standard axioms. Crowding unverified, independently
written, handoffs not read or used. Nothing submitted
upstream (no fork); Musemath entry 412 QUEUED behind 411.
